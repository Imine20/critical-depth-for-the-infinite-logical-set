module

public import Depth.AppJAdjacent

/-!
# The stabilizer consists exactly of independent Shor block checks
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open FaultStabilizerTrace

variable {m n : ℕ}

theorem fixed_orthogonal (V : GlobalV m n) (hV : V.conjTranspose * V = 1)
    {A D : Operator (Register m n)} (hA : IsPauli A) (hD : IsPauli D)
    (ha : A * V = V) (hd : D * V = V) (hne : A ≠ D) : (A * D).trace = 0 := by
  obtain ⟨a,p,rfl⟩ := hA
  obtain ⟨b,q,rfl⟩ := hD
  rw [pauliMatrix_eq_phase_smul a,pauliMatrix_eq_phase_smul b] at hne ⊢
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  by_cases hp : p = q
  · subst q
    exfalso
    rw [pauliMatrix_eq_phase_smul a,Matrix.smul_mul] at ha
    rw [pauliMatrix_eq_phase_smul b,Matrix.smul_mul] at hd
    have hn : pauliMatrix 0 p * V ≠ 0 := by
      intro h
      rw [h,smul_zero] at ha
      apply ReviewV2.isometric_matrix_ne_neg V hV (0,0)
      rw [← ha,neg_zero]
    exact hne (congrArg (fun c : ℂ => c • pauliMatrix 0 p)
      (smul_left_injective ℂ hn (ha.trans hd.symm)))
  · rw [pauli_mul_trace_eq_zero_of_ne hp,smul_zero,smul_zero]

/-- Trace orthogonality rules out any additional Pauli fixing the product
encoding. The choice of parity coordinates does not change this subgroup. -/
theorem fixed_exact (hm : Odd (m+1)) (C : Code n (fun _ => 2) (2^1) 1)
    (S : PauliGroupOn n) (hS : ∀ U ∈ S, IsPauli U.val)
    (hspace : Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, U.val.mulVec v = v})
    (U : Matrix.unitaryGroup (Register m n) ℂ) :
    U ∈ fixedPaulis (enc hm C.encoding) ↔
      ∃ t : Fin (m+1) → S, U.val = block (fun i => (t i).val.val) := by
  classical
  let Y := enc hm C.encoding
  have hy : Y.conjTranspose * Y = 1 := enc_iso hm C.isometry
  let D (t : Fin (m+1) → S) := block (fun i => (t i).val.val)
  have hpauli (t) : IsPauli (D t) := block_pauli_mem _ (fun i => hS _ (t i).2)
  have hfix (t) : D t * Y = Y := enc_fix hm C.encoding _
    (fun i => encoding_fixed_of_fixedSpace C S hspace _ (t i).2)
  constructor
  · rintro ⟨hu,hu'⟩
    have hfinite : (S : Set (Matrix.unitaryGroup (QubitBasis n) ℂ)).Finite := by
      have h := (ReviewV2.pauliOperator_set_finite n).preimage
        (f := fun u : Matrix.unitaryGroup (QubitBasis n) ℂ => u.val) Subtype.val_injective.injOn
      exact h.subset (fun u h => hS u h)
    let _ : Fintype S := hfinite.fintype
    by_contra! hn
    have hz (t) : (U.val * D t).trace = 0 :=
      fixed_orthogonal Y hy hu (hpauli t) hu' (hfix t) (hn t)
    have hs : (∑ t, D t) = (Fintype.card (Fin (m+1) → S) : ℂ) • (Y * Y.conjTranspose) :=
      product_sum hm C S hspace
    have ht : (U.val * ∑ t, D t).trace = 0 := by
      rw [Matrix.mul_sum,Matrix.trace_sum]
      simp [hz]
    change U.val * Y = Y at hu'
    rw [hs,Matrix.mul_smul,← Matrix.mul_assoc,hu',Matrix.trace_smul,Matrix.trace_mul_comm,
      hy,Matrix.trace_one,smul_eq_mul] at ht
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ht
  · rintro ⟨t,h⟩
    change U.val = D t at h
    change IsPauli U.val ∧ U.val * Y = Y
    rw [h]
    exact ⟨hpauli t,hfix t⟩

def shorChecks (m r : ℕ) : Set (Matrix.unitaryGroup (Register m (area r)) ℂ) :=
  {U | ∃ t : Fin (m+1) → physicalShorStabilizer (r+1) (r+1),
    U.val = block (fun i => (t i).val.val)}

theorem block_stabilizer (hm : Odd (m+1)) (r : ℕ) :
    (fixedPaulis (V hm r) : Set (Matrix.unitaryGroup (Register m (area r)) ℂ)) =
      shorChecks m r := by
  have hpauli : physicalShorStabilizer (r+1) (r+1) ≤
      PauliGroup.physicalPauliGroup (area r) := by
    apply (Subgroup.closure_le (PauliGroup.physicalPauliGroup (area r))).mpr
    rintro U (⟨a,_,rfl⟩ | ⟨i,j,rfl⟩)
    · exact ⟨0,physicalXWord a,rfl⟩
    · exact ⟨0,physicalZWord (rowPairZMask i j),rfl⟩
  ext U
  exact fixed_exact hm (physicalShorCode (columns := r) 0) _
    (fun _ h => hpauli h) (physicalShorCode_range_eq_stabilizer 0) U

theorem gauge_generated (hm : Odd (m+1)) (r : ℕ) :
    gauges hm r = Subgroup.closure (shorChecks m r ∪ adjacentGenerators m r) := by
  rw [gauges_eq_adjacent,← block_stabilizer hm r,Subgroup.closure_union,Subgroup.closure_eq]

end CriticalDepth.AppendixJ
