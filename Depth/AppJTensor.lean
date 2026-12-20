module

public import Depth.AppJLabels

/-!
# Reindexing the physical and logical tensor products
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

abbrev Reg (n : ℕ) := QubitBasis n
abbrev BlockOp (n : ℕ) := Operator (Reg n)
abbrev Vect (n : ℕ) := Matrix (Reg n) B ℂ
abbrev Register (m n : ℕ) := QubitBasis ((m+1) * n)
abbrev GlobalV (m n : ℕ) := Matrix (Register m n) (Joint m) ℂ
abbrev Pattern (n : ℕ) := Fin n → SinglePauli

variable {n m : ℕ}

def layout (m n : ℕ) : Register m n ≃ (Fin (m+1) → Reg n) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x s := x (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  left_inv x := by
    funext s
    exact congrArg x (finProdFinEquiv.apply_symm_apply s)
  right_inv x := by
    funext i j
    exact congrArg (fun z => x z.1 z.2) (finProdFinEquiv.symm_apply_apply (i,j))

def pack (p : Fin (m+1) → Pattern n) : Pattern ((m+1)*n) :=
  fun s => p (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

def part (p : Pattern ((m+1)*n)) (i : Fin (m+1)) : Pattern n :=
  fun j => p (finProdFinEquiv (i,j))

theorem pack_part (p : Pattern ((m+1)*n)) : pack (part p) = p := by
  funext s
  exact congrArg p (finProdFinEquiv.apply_symm_apply s)

theorem part_pack (p : Fin (m+1) → Pattern n) : part (pack p) = p := by
  funext i j
  simp [part,pack]

theorem weight_sum (p : Pattern ((m+1)*n)) :
    (pauliSupport p).card = ∑ i, (pauliSupport (part p i)).card := by
  classical
  simp only [pauliSupport,Finset.card_filter]
  let f := fun s => if p s ≠ .I then 1 else 0
  change ∑ s, f s = _
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem weight_pack (p : Fin (m+1) → Pattern n) :
    (pauliSupport (pack p)).card = ∑ i, (pauliSupport (p i)).card := by
  rw [weight_sum,part_pack]

def block (A : Fin (m+1) → BlockOp n) : Operator (Register m n) :=
  (tensorEntries A).submatrix (layout m n) (layout m n)

def logical (hm : Odd (m+1)) (A : Fin (m+1) → Operator B) : Operator (Joint m) :=
  (tensorEntries A).submatrix (label hm) (label hm)

def enc (hm : Odd (m+1)) (V : Vect n) : GlobalV m n :=
  (tensorEntries (fun _ : Fin (m+1) => V)).submatrix (layout m n) (label hm)

theorem block_pauli (p : Fin (m+1) → Pattern n) :
    pauliMatrix 0 (pack p) = block (fun i => pauliMatrix 0 (p i)) := by
  classical
  ext x y
  change _ = ∏ i, pauliMatrix 0 (p i) (layout m n x i) (layout m n y i)
  simp only [pauliMatrix_zero_eq_tensorEntries,tensorEntries]
  let f := fun s => (pack p s).matrix (x s) (y s)
  change ∏ s, f s = _
  rw [← finProdFinEquiv.prod_comp f,Fintype.prod_prod_type]
  unfold f
  have h (i : Fin (m+1)) (j : Fin n) : pack p (finProdFinEquiv (i,j)) = p i j :=
    congrFun (congrFun (part_pack p) i) j
  simp only [h]
  rfl

theorem block_one (m n : ℕ) :
    block (fun _ : Fin (m+1) => (1 : BlockOp n)) = 1 := by
  rw [block,tensorEntries_one,Matrix.submatrix_one_equiv]

theorem block_mul (A D : Fin (m+1) → BlockOp n) :
    block A * block D = block (fun i => A i * D i) := by
  unfold block
  rw [Matrix.submatrix_mul_equiv,tensorEntries_mul]

theorem block_star (A : Fin (m+1) → BlockOp n) :
    (block A).conjTranspose = block (fun i => (A i).conjTranspose) := by
  unfold block
  rw [Matrix.conjTranspose_submatrix,tensorEntries_conjTranspose]

theorem block_unitary (A : Fin (m+1) → BlockOp n) (hA : ∀ i, IsUnitary (A i)) :
    IsUnitary (block A) := by
  change (block A).conjTranspose * block A = 1 ∧ block A * (block A).conjTranspose = 1
  rw [block_star,block_mul,block_mul]
  have hleft (i) : (A i).conjTranspose * A i = 1 := (hA i).1
  have hright (i) : A i * (A i).conjTranspose = 1 := (hA i).2
  simp only [hleft,hright,block_one,and_self]

theorem block_pauli_mem (A : Fin (m+1) → BlockOp n) (hA : ∀ i, IsPauli (A i)) :
    IsPauli (block A) := by
  classical
  choose a p hp using hA
  have hphase (i) : A i = (Complex.I ^ (a i).val) • pauliMatrix 0 (p i) := by
    rw [hp i,pauliMatrix_eq_phase_smul]
  have he : block A = (∏ i, Complex.I ^ (a i).val) • pauliMatrix 0 (pack p) := by
    rw [block_pauli]
    unfold block
    rw [funext hphase, tensorEntries_smul]
    rfl
  let z := ∑ i, (a i).val
  have hpow : Complex.I ^ z = Complex.I ^ (z % 4) := by
    conv_lhs => rw [← Nat.mod_add_div z 4,pow_add,pow_mul]
    rw [show Complex.I ^ 4 = 1 by norm_num [show (4:ℕ)=2*2 by decide,pow_mul],one_pow,mul_one]
  exact ⟨⟨z % 4,Nat.mod_lt _ (by decide)⟩,pack p,by
    rw [he,pauliMatrix_eq_phase_smul ⟨z % 4,Nat.mod_lt _ (by decide)⟩ (pack p),
      Finset.prod_pow_eq_pow_sum]
    exact congrArg (fun c : ℂ => c • pauliMatrix 0 (pack p)) hpow⟩

theorem enc_iso (hm : Odd (m+1)) {V : Vect n} (hV : V.conjTranspose * V = 1) :
    (enc hm V).conjTranspose * enc hm V = 1 := by
  unfold enc
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    ← tensorEntries_conjTranspose,← tensorEntries_mul]
  simp only [hV,tensorEntries_one,Matrix.submatrix_one_equiv]

theorem enc_projector (hm : Odd (m+1)) (V : Vect n) :
    enc hm V * (enc hm V).conjTranspose =
      block (fun _ => V * V.conjTranspose) := by
  unfold enc block
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    ← tensorEntries_conjTranspose,← tensorEntries_mul]

theorem enc_action (hm : Odd (m+1)) (V : Vect n)
    (A : Fin (m+1) → BlockOp n) (D : Fin (m+1) → Operator B)
    (h : ∀ i, A i * V = V * D i) :
    block A * enc hm V = enc hm V * logical hm D := by
  unfold enc block logical
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← tensorEntries_mul,← tensorEntries_mul]
  simp only [h]

theorem enc_fix (hm : Odd (m+1)) (V : Vect n)
    (A : Fin (m+1) → BlockOp n) (h : ∀ i, A i * V = V) :
    block A * enc hm V = enc hm V := by
  unfold enc block
  rw [Matrix.submatrix_mul_equiv,← tensorEntries_mul]
  simp only [h]

theorem enc_comp (hm : Odd (m+1)) (V : Vect n) (p : Pattern ((m+1)*n)) :
    (enc hm V).conjTranspose * pauliMatrix 0 p * enc hm V =
    logical hm (fun i => V.conjTranspose * pauliMatrix 0 (part p i) * V) := by
  have h : pauliMatrix 0 p = block (fun i => pauliMatrix 0 (part p i)) :=
    (congrArg (pauliMatrix 0) (pack_part p)).symm.trans (block_pauli _)
  rw [h]
  unfold enc block logical
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← tensorEntries_conjTranspose,← tensorEntries_mul,← tensorEntries_mul]

end CriticalDepth.AppendixJ
