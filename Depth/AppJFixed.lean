module

public import Depth.AppJTensor

/-!
# The stabilizer space of the product encoding
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open PauliGroup FaultStabilizerTrace

variable {m n : ℕ}

def fixedPaulis (V : GlobalV m n) : PauliGroupOn ((m+1)*n) where
  carrier := {U | IsPauli U.val ∧ U.val * V = V}
  one_mem' := ⟨isPauli_one _, Matrix.one_mul _⟩
  mul_mem' := by
    rintro U W ⟨hU,hU'⟩ ⟨hW,hW'⟩
    refine ⟨isPauli_mul hU hW, ?_⟩
    change U.val * W.val * V = V
    rw [Matrix.mul_assoc, hW', hU']
  inv_mem' := by
    rintro U ⟨hU,hU'⟩
    refine ⟨isPauli_star hU, ?_⟩
    change star U.val * V = V
    calc
      _ = star U.val * (U.val * V) := by rw [hU']
      _ = V := by rw [← Matrix.mul_assoc,U.2.1,Matrix.one_mul]

theorem product_sum (hm : Odd (m+1)) (C : Code n (fun _ => 2) (2^1) 1)
    (S : PauliGroupOn n) [Fintype S]
    (hspace : Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, U.val.mulVec v = v}) :
    (∑ t : Fin (m+1) → S, block (fun i => (t i).val.val)) =
      (Fintype.card (Fin (m+1) → S) : ℂ) • (enc hm C.encoding * (enc hm C.encoding).conjTranspose) := by
  let F (s : S) : BlockOp n := s.val.val
  let D (t : Fin (m+1) → S) : Operator (Register m n) := block (F ∘ t)
  let V := enc hm C.encoding
  change (∑ t, D t) = (Fintype.card (Fin (m+1) → S) : ℂ) • (V * V.conjTranspose)
  calc
    _ = block (fun _ : Fin (m+1) => ∑ s, F s) := by
      unfold D block
      rw [tensorEntries_sum (fun _ : Fin (m+1) => F)]
      ext x y
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Function.comp_def]
    _ = _ := by
      have he : (∑ s, F s) = (Fintype.card S : ℂ) •
          (C.encoding * C.encoding.conjTranspose) :=
        subgroup_sum_eq_card_smul_projector C.encoding C.isometry S hspace
      dsimp only [V]
      rw [he,enc_projector]
      unfold block
      rw [tensorEntries_smul (fun _ : Fin (m+1) => (Fintype.card S : ℂ))
        (fun _ => C.encoding * C.encoding.conjTranspose)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
      rfl

theorem product_fixed (hm : Odd (m+1)) (C : Code n (fun _ => 2) (2^1) 1)
    (hs : IsStabilizer C) :
    Set.range (fun v => (enc hm C.encoding).mulVec v) =
      {v | ∀ U ∈ fixedPaulis (enc hm C.encoding), U.val.mulVec v = v} := by
  classical
  let V := enc hm C.encoding
  ext w
  constructor
  · rintro ⟨v,rfl⟩ U ⟨_,hU⟩
    rw [Matrix.mulVec_mulVec,hU]
  intro hw
  obtain ⟨S,hS,hspace⟩ := hs
  have hfinite : (S : Set (Matrix.unitaryGroup (QubitBasis n) ℂ)).Finite := by
    have h := (ReviewV2.pauliOperator_set_finite n).preimage
      (f := fun U : Matrix.unitaryGroup (QubitBasis n) ℂ => U.val) Subtype.val_injective.injOn
    exact h.subset (fun U hU => hS U hU)
  let _ : Fintype S := hfinite.fintype
  let F (s : S) : BlockOp n := s.val.val
  let D (t : Fin (m+1) → S) : Operator (Register m n) := block (F ∘ t)
  have hDw (t) : (D t).mulVec w = w := by
    have hunit : IsUnitary (D t) := block_unitary _
      (fun i => ⟨(t i).val.2.1,(t i).val.2.2⟩)
    let U : Matrix.unitaryGroup (Register m n) ℂ := ⟨D t,hunit⟩
    have hmem : U ∈ fixedPaulis V := by
      refine ⟨block_pauli_mem (F ∘ t) (fun i => hS _ (t i).2), ?_⟩
      exact enc_fix hm C.encoding (F ∘ t)
        (fun i => encoding_fixed_of_fixedSpace C S hspace _ (t i).2)
    exact hw U hmem
  have hsum : (∑ t, D t) =
      (Fintype.card (Fin (m+1) → S) : ℂ) • (V * V.conjTranspose) :=
    product_sum hm C S hspace
  refine ⟨V.conjTranspose.mulVec w, ?_⟩
  change V.mulVec (V.conjTranspose.mulVec w) = w
  rw [Matrix.mulVec_mulVec]
  have he := congrArg (fun A : Operator (Register m n) => A.mulVec w) hsum
  simp only [Matrix.sum_mulVec, hDw, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul, Matrix.smul_mulVec] at he
  exact (smul_right_injective _ (show (Fintype.card (Fin (m+1) → S) : ℂ) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)) (by simpa only [Nat.cast_smul_eq_nsmul] using he.symm)

/-- This subgroup bounds the generated gauge group from above. -/
def gaugeBound (V : GlobalV m n) : PauliGroupOn ((m+1)*n) where
  carrier := {U | IsPauli U.val ∧ ∃ Z : Matrix.unitaryGroup (Gauge m) ℂ,
    U.val * V = V * ((1 : Operator (Fin 2)) ⊗ₖ Z.val)}
  one_mem' := by
    refine ⟨isPauli_one _, 1, ?_⟩
    change (1 : Operator _) * V = V * ((1 : Operator (Fin 2)) ⊗ₖ (1 : Operator (Gauge m)))
    rw [Matrix.one_mul,Matrix.one_kronecker_one,Matrix.mul_one]
  mul_mem' := by
    rintro U W ⟨hU,A,hA⟩ ⟨hW,D,hD⟩
    refine ⟨isPauli_mul hU hW, A*D, ?_⟩
    change U.val * W.val * V = V * ((1 : Operator (Fin 2)) ⊗ₖ (A.val * D.val))
    rw [Matrix.mul_assoc,hD,← Matrix.mul_assoc,hA,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  inv_mem' := by
    rintro U ⟨hU,A,hA⟩
    refine ⟨isPauli_star hU, A⁻¹, ?_⟩
    let T := (1 : Operator (Fin 2)) ⊗ₖ A.val
    let R := (1 : Operator (Fin 2)) ⊗ₖ star A.val
    have hTR : T * R = 1 := by
      unfold T R
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,A.2.2,Matrix.one_kronecker_one]
    change star U.val * V = V * R
    calc
      _ = star U.val * ((V * T) * R) := by rw [Matrix.mul_assoc,hTR,Matrix.mul_one]
      _ = _ := by
        change U.val * V = V * T at hA
        rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, U.2.1, Matrix.one_mul]

theorem fixed_le_gaugeBound (V : GlobalV m n) : fixedPaulis V ≤ gaugeBound V := by
  rintro U ⟨hU,hU'⟩
  refine ⟨hU,1,?_⟩
  change U.val * V = V * ((1 : Operator (Fin 2)) ⊗ₖ (1 : Operator (Gauge m)))
  rw [Matrix.one_kronecker_one,Matrix.mul_one,hU']

theorem mem_gaugeBound {V : GlobalV m n} (hi : V.conjTranspose * V = 1)
    (p : Pattern ((m+1)*n)) (A : Operator (Gauge m))
    (he : pauliMatrix 0 p * V = V * ((1 : Operator (Fin 2)) ⊗ₖ A)) :
    unphasedPauliUnitary p ∈ gaugeBound V := by
  let P := pauliMatrix 0 p
  let T := (1 : Operator (Fin 2)) ⊗ₖ A
  have hu : P.conjTranspose * P = 1 := (unphased_pauliMatrix_isUnitary p).1
  have ht : T.conjTranspose * T = 1 := by
    have hh : P * V = V * T := he
    calc
      _ = (V*T).conjTranspose * (V*T) := by
        rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.conjTranspose,
          hi,Matrix.one_mul]
      _ = 1 := by
        rw [← hh,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc P.conjTranspose,
          hu,Matrix.one_mul,hi]
  unfold T at ht
  rw [conjTranspose_kronecker_operators, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul] at ht
  have hA : star A * A = 1 := by
    change A.conjTranspose * A = 1
    ext i j
    simpa [Matrix.kronecker_apply,Matrix.one_apply] using
      congrFun (congrFun ht (0,i)) (0,j)
  exact ⟨⟨0,p,rfl⟩,⟨A,hA,mul_eq_one_comm.mp hA⟩,he⟩

end CriticalDepth.AppendixJ
