module

public import Depth.AppJTensor

/-!
# Block logical X and Z strings on the protected and gauge factors
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open Manuscript20261114.CSSCode

variable {m : ℕ}

abbrev area (r : ℕ) := (r+1)*(r+1)
abbrev squareV (r : ℕ) : Vect (area r) := physicalShorEncoding (r+1) r
abbrev V (hm : Odd (m+1)) (r : ℕ) : GlobalV m (area r) := enc hm (squareV r)

theorem V_iso (hm : Odd (m+1)) (r : ℕ) : (V hm r).conjTranspose * V hm r = 1 :=
  enc_iso hm (physicalShorEncoding_isometry (0 : Fin (r+1)))

def code (hm : Odd (m+1)) (r : ℕ) : Code ((m+1)*area r) (fun _ => 2) 2 (2^m) :=
  ⟨V hm r, V_iso hm r⟩

def xSite (r : ℕ) (a : Bit) : Pattern (area r) :=
  if a = 0 then (fun _ => .I) else physicalXWord (fullXColumn 0)

def zSite (r : ℕ) (a : Bit) : Pattern (area r) :=
  if a = 0 then (fun _ => .I) else physicalZWord (fullZRow 0)

def X (r : ℕ) (a : Word m) := pack (fun i => xSite r (a i))

def Z (r : ℕ) (a : Word m) := pack (fun i => zSite r (a i))

def xOp (a : Bit) : Operator B :=
  if a = 0 then 1 else SinglePauli.X.matrix ⊗ₖ (1 : Operator (Fin 1))

def zOp (a : Bit) : Operator B := Matrix.diagonal fun b => cssSign (a * shorLogicalEquiv b)

theorem ident_word (n : ℕ) : pauliMatrix 0 (fun _ : Fin n => .I) = 1 := by
  rw [pauliMatrix_zero_eq_tensorEntries]
  exact tensorEntries_one (R := ℂ) (α := fun _ : Fin n => Fin 2)

theorem action_xSite (r : ℕ) (a : Bit) :
    pauliMatrix 0 (xSite r a) * squareV r = squareV r * xOp a := by
  unfold xSite xOp
  split
  · rw [ident_word,Matrix.one_mul,Matrix.mul_one]
  · exact physicalShorEncoding_fullXColumn 0

theorem action_zSite (r : ℕ) (a : Bit) :
    pauliMatrix 0 (zSite r a) * squareV r = squareV r * zOp a := by
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) a with rfl | rfl
  · have h : zOp 0 = 1 := by
      ext i j
      simp [zOp,Matrix.diagonal_apply,cssSign,Matrix.one_apply]
    rw [h,show zSite r 0 = fun _ => .I by simp [zSite],ident_word,Matrix.one_mul,Matrix.mul_one]
  · have h : zOp 1 = Matrix.diagonal logicalZ := by
      unfold zOp
      congr 1
      funext i
      rw [one_mul]
      rfl
    rw [h,show zSite r 1 = physicalZWord (fullZRow 0) by simp [zSite]]
    exact physicalShorEncoding_fullZRow 0

theorem xOp_entry (a : Bit) (u v : B) :
    xOp a u v = if shorLogicalEquiv u = shorLogicalEquiv v + a then 1 else 0 := by
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) a with rfl | rfl
  · simp [xOp,Matrix.one_apply]
  · obtain ⟨b,p⟩ := u
    obtain ⟨c,t⟩ := v
    fin_cases p
    fin_cases t
    fin_cases b <;> fin_cases c <;>
      norm_num [xOp,Matrix.kronecker_apply,SinglePauli.matrix,Matrix.one_apply,
        shorLogicalEquiv,qubitBitEquiv] <;> decide

theorem action_X (hm : Odd (m+1)) (r : ℕ) (a : Word m) :
    pauliMatrix 0 (X r a) * V hm r = V hm r * logical hm (fun i => xOp (a i)) := by
  rw [X,block_pauli]
  exact enc_action hm _ _ _ (fun i => action_xSite r (a i))

theorem action_Z (hm : Odd (m+1)) (r : ℕ) (a : Word m) :
    pauliMatrix 0 (Z r a) * V hm r = V hm r * logical hm (fun i => zOp (a i)) := by
  rw [Z,block_pauli]
  exact enc_action hm _ _ _ (fun i => action_zSite r (a i))

theorem logical_X_entry (hm : Odd (m+1)) (a : Word m) (u v : Joint m) :
    logical hm (fun i => xOp (a i)) u v = if bits u = bits v + a then 1 else 0 := by
  change (∏ i, xOp (a i) (label hm u i) (label hm v i)) = _
  simp only [xOp_entry,label_bit]
  split
  next h =>
    apply Finset.prod_eq_one
    intro i _
    exact ite_eq_left (congrFun h i)
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem logical_Z_diag (hm : Odd (m+1)) (a : Word m) :
    logical hm (fun i => zOp (a i)) = Matrix.diagonal
      (fun u => cssSign (∑ i, a i * bits u i)) := by
  classical
  ext u v
  change (∏ i, zOp (a i) (label hm u i) (label hm v i)) = _
  by_cases h : u = v
  · subst v
    simp only [Matrix.diagonal_apply_eq,zOp,label_bit,cssSign_sum]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show label hm u ≠ label hm v from fun he => h ((label hm).injective he))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.diagonal_apply_ne _ hi

def shift (a : Word m) : Operator (Gauge m) :=
  fun g h => if evenWord g = evenWord h + a then 1 else 0

def phase (a : Word m) (g : Gauge m) : ℂ := cssSign (∑ i, a i * evenWord g i)

theorem logical_X_even (hm : Odd (m+1)) (a : Word m) (ha : parity a = 0) :
    logical hm (fun i => xOp (a i)) = (1 : Operator (Fin 2)) ⊗ₖ shift a := by
  ext ⟨b,g⟩ ⟨c,h⟩
  rw [logical_X_entry,Matrix.kronecker_apply,Matrix.one_apply]
  by_cases hbc : b = c
  · subst c
    have hi : bits (b,g) = bits (b,h) + a ↔ evenWord g = evenWord h + a := by
      simp only [funext_iff,bits,Pi.add_apply,add_assoc,add_right_inj]
    simp [hi,shift]
  · have hne : bits (b,g) ≠ bits (c,h) + a := by
      intro he
      have hp := congrArg parity he
      rw [parity_bits hm,parity_add,parity_bits hm,ha,add_zero] at hp
      exact hbc (qubitBitEquiv.injective hp)
    simp [hne,hbc]

theorem logical_Z_even (hm : Odd (m+1)) (a : Word m) (ha : parity a = 0) :
    logical hm (fun i => zOp (a i)) = (1 : Operator (Fin 2)) ⊗ₖ Matrix.diagonal (phase a) := by
  rw [logical_Z_diag]
  ext ⟨b,g⟩ ⟨c,h⟩
  have he (x : Fin 2) (y : Gauge m) : ∑ i, a i * bits (x,y) i = ∑ i, a i * evenWord y i := by
    simp only [bits,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    change parity a * qubitBitEquiv x + _ = _
    rw [ha,zero_mul,zero_add]
  by_cases hbc : b = c <;> by_cases hgh : g = h <;>
    simp [hbc,hgh,he,phase]

end CriticalDepth.AppendixJ
