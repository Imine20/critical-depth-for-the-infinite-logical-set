module

public import Depth.AppJStabilizer
public import Depth.AppJMaskEntries

/-!
# Every Pauli commuting with the Shor checks has blockwise logical Pauli action
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open Manuscript20261114.CSSCode

variable {m : ℕ}

theorem signed_coordinates (hm : Odd (m+1)) (W : Operator (Joint m)) (a b : Word m)
    (hz : ∀ i, W * lz hm (singleton i) = cssSign (a i) • (lz hm (singleton i) * W))
    (hx : ∀ i, W * lx hm (singleton i) = cssSign (b i) • (lx hm (singleton i) * W)) :
    ∃ c : ℂ, W = c • (lx hm a * lz hm b) := by
  let f (y : Word m) := W (coord hm (y+a)) (coord hm y)
  have hf (i) (y : Word m) : f (y + singleton i) = cssSign (b i) * f y := by
    have he := congrFun (congrFun (hx i) (coord hm (y + singleton i + a))) (coord hm y)
    rw [mul_lx,Matrix.smul_apply,lx_mul,show y + singleton i + a + singleton i = y+a by
      rw [add_right_comm y,plus_self]] at he
    exact he
  refine ⟨f 0,?_⟩
  ext u v
  obtain ⟨x,rfl⟩ := (coord hm).surjective u
  obtain ⟨y,rfl⟩ := (coord hm).surjective v
  rw [Matrix.smul_apply,mul_lz,lx_entry,smul_eq_mul]
  by_cases he : x = y+a
  · subst x
    rw [ite_eq_left rfl,one_mul]
    exact character_of_coordinates f b hf y
  rw [ite_eq_right he,zero_mul,mul_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hu := congrFun (congrFun (hz i) (coord hm x)) (coord hm y)
  rw [mul_lz,Matrix.smul_apply,lz_mul,dot_singleton,dot_singleton,
    smul_eq_mul,← mul_assoc,← cssSign_add,mul_comm _ (cssSign (y i))] at hu
  by_contra hn
  have e := sign_inj (mul_right_cancel₀ hn hu)
  apply hi
  change x i = y i + a i
  rw [e,add_comm,← add_assoc,twice,zero_add]

theorem restrict_commutation (hm : Odd (m+1)) (r : ℕ)
    {P Q : Operator (Register m (area r))} {W T : Operator (Joint m)}
    (hP : P * V hm r = V hm r * W) (hQ : Q * V hm r = V hm r * T)
    {c : ℂ} (h : P * Q = c • (Q * P)) : W * T = c • (T * W) := by
  have he : V hm r * (W*T) = V hm r * (c • (T*W)) := by
    rw [← Matrix.mul_assoc,← hP,Matrix.mul_assoc,← hQ,← Matrix.mul_assoc,
      h,Matrix.smul_mul,Matrix.mul_assoc,hP,← Matrix.mul_assoc,hQ,
      Matrix.mul_smul,Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc,V_iso,Matrix.one_mul] using
    congrArg (fun A => (V hm r).conjTranspose * A) he

theorem signed_pauli {n : ℕ} (P Q : Operator (Reg n))
    (hP : IsPauli P) (hQ : IsPauli Q) :
    ∃ b : Bit, P * Q = cssSign b • (Q * P) := by
  obtain ⟨a,p,rfl⟩ := hP
  obtain ⟨b,q,rfl⟩ := hQ
  rcases pauliMatrix_commute_or_anticommute a b p q with h | h
  · exact ⟨0,by simpa [cssSign] using h⟩
  · exact ⟨1,by simpa [cssSign] using h⟩

def HasMask (hm : Odd (m+1)) (r : ℕ) (P : Operator (Register m (area r)))
    (a b : Word m) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ P * V hm r = V hm r * (c • (lx hm a * lz hm b))

theorem classify_pauli (hm : Odd (m+1)) (r : ℕ) (P : Operator (Register m (area r)))
    (hP : IsPauli P) (hu : IsUnitary P)
    (hc : ∀ S ∈ shorChecks m r, S.val * P = P * S.val) :
    ∃ a b, HasMask hm r P a b := by
  rw [← block_stabilizer hm r] at hc
  let W := (V hm r).conjTranspose * P * V hm r
  have hW : P * V hm r = V hm r * W :=
    code_preservation_of_stabilizer_commutation (code hm r) (fixedPaulis (V hm r))
      (product_fixed hm (physicalShorCode (columns := r) 0) (physicalShorCode_isStabilizer 0))
      P hc
  have hz (i : Fin (m+1)) : ∃ a : Bit,
      W * lz hm (singleton i) = cssSign a • (lz hm (singleton i) * W) := by
    obtain ⟨a,ha⟩ := signed_pauli P (pauliMatrix 0 (Z r (singleton i))) hP ⟨0,_,rfl⟩
    exact ⟨a,restrict_commutation hm r hW (action_Z hm r (singleton i)) ha⟩
  have hx (i : Fin (m+1)) : ∃ b : Bit,
      W * lx hm (singleton i) = cssSign b • (lx hm (singleton i) * W) := by
    obtain ⟨b,hb⟩ := signed_pauli P (pauliMatrix 0 (X r (singleton i))) hP ⟨0,_,rfl⟩
    exact ⟨b,restrict_commutation hm r hW (action_X hm r (singleton i)) hb⟩
  choose a ha using hz
  choose b hb using hx
  obtain ⟨c,he⟩ := signed_coordinates hm W a b ha hb
  refine ⟨a,b,c,?_,by rw [← he,hW]⟩
  intro h
  rw [he,h,zero_smul,Matrix.mul_zero] at hW
  have hh := congrArg (fun A : GlobalV m (area r) => star P * A) hW
  rw [← Matrix.mul_assoc,hu.1,Matrix.one_mul,Matrix.mul_zero] at hh
  apply ReviewV2.isometric_matrix_ne_neg _ (V_iso hm r) (0,0)
  rw [hh,neg_zero]

end CriticalDepth.AppendixJ
