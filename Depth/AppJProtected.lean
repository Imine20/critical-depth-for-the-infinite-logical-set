module

public import Depth.AppJBare

/-!
# Products of all block columns and rows form a protected Pauli pair
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open Manuscript20261114.CSSCode

variable {m : ℕ}

def protectedSign : Operator (Fin 2) := Matrix.diagonal fun b => cssSign (qubitBitEquiv b)

theorem logical_all_Z (hm : Odd (m+1)) :
    logical hm (fun _ => zOp 1) =
      protectedSign ⊗ₖ (1 : Operator (Gauge m)) := by
  rw [logical_Z_diag hm (fun _ => 1)]
  ext ⟨b,g⟩ ⟨c,h⟩
  have he (x : Fin 2) (y : Gauge m) : ∑ i, bits (x,y) i = qubitBitEquiv x :=
    parity_bits hm (x,y)
  by_cases hbc : b = c <;> by_cases hgh : g = h <;>
    simp [hbc,hgh,he,protectedSign]

theorem all_Z_action (hm : Odd (m+1)) (r : ℕ) :
    pauliMatrix 0 (Z r (fun _ : Fin (m+1) => 1)) * V hm r =
      V hm r * (protectedSign ⊗ₖ (1 : Operator (Gauge m))) := by
  rw [action_Z,logical_all_Z]

theorem weight_zSite (r : ℕ) :
    (pauliSupport (zSite r 1)).card = r+1 := by
  let e := shorSiteEquiv (r+1) (r+1)
  let z : Mask (r+1) (r+1) := fullZRow 0
  have hmap : (pauliSupport (zSite r 1)).map e.toEmbedding = support 0 z := by
    ext a
    obtain ⟨s, rfl⟩ := e.surjective a
    rw [Finset.mem_map_equiv]
    simp only [Equiv.symm_apply_apply,pauliSupport,support,Finset.mem_filter,
      Finset.mem_univ,true_and,Pi.zero_apply,ne_eq,not_true_eq_false,false_or]
    rw [show zSite r 1 = physicalZWord z by simp [zSite,z]]
    change (if z (e s) = 0 then SinglePauli.I else .Z) ≠ .I ↔ z (e s) ≠ 0
    by_cases h : z (e s) = 0 <;> simp [h]
  rw [← Finset.card_map (f := e.toEmbedding),hmap]
  exact fullZRow_weight _

theorem weight_all_Z (r m : ℕ) :
    (pauliSupport (Z r (fun _ : Fin (m+1) => 1))).card = (m+1)*(r+1) := by
  rw [Z,weight_pack]
  simp [weight_zSite]

theorem all_Z_bare (hm : Odd (m+1)) (r : ℕ) :
    BareLogical (V hm r) (gauges hm r) (Z r (fun _ : Fin (m+1) => 1)) := by
  refine ⟨protected_commutes hm r _ _ (all_Z_action hm r),?_⟩
  rintro ⟨c,hc⟩
  rw [all_Z_action] at hc
  have e := congrArg (fun A => (V hm r).conjTranspose * A) hc
  rw [← Matrix.mul_assoc,V_iso,Matrix.one_mul,Matrix.mul_smul,V_iso] at e
  have e₀ := congrFun (congrFun e (0,0)) (0,0)
  have e₁ := congrFun (congrFun e (1,0)) (1,0)
  norm_num [protectedSign,cssSign,qubitBitEquiv] at e₀ e₁
  have h := e₀.trans e₁.symm
  norm_num at h

theorem protected_anticommute (hm : Odd (m+1)) (r : ℕ) :
    let a : Word m := fun _ => 1
    pauliMatrix 0 (X r a) * pauliMatrix 0 (Z r a) =
      -(pauliMatrix 0 (Z r a) * pauliMatrix 0 (X r a)) := by
  intro a
  refine (pauliMatrix_commute_or_anticommute 0 0 (X r a) (Z r a)).resolve_left ?_
  intro h
  have e := congrArg (fun A => (V hm r).conjTranspose * (A * V hm r)) h
  dsimp only [a] at e
  simp only [Matrix.mul_assoc,all_X_action hm r,all_Z_action hm r] at e
  simp only [← Matrix.mul_assoc _ (V hm r),all_X_action hm r,all_Z_action hm r] at e
  simp only [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul] at e
  rw [← Matrix.mul_assoc,V_iso,Matrix.one_mul,← Matrix.mul_assoc,V_iso,Matrix.one_mul] at e
  have h₁ := congrFun (congrFun e (1,0)) (0,0)
  norm_num [protectedFlip,protectedSign,Matrix.mul_diagonal,Matrix.diagonal_mul,
    cssSign,qubitBitEquiv] at h₁

end CriticalDepth.AppendixJ
