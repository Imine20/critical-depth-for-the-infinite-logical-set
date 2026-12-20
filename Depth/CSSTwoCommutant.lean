module

public import Depth.CSSCircuitRigidity
public import Depth.CSSPlantedHyperplane

/-!
# Single-site probes detect a change of parity

If every one-site Pauli at a cut preserves a given input parity,
conjugating the parity projector to that cut gives a matrix commuting
with all site Paulis. The Z tests make it diagonal, and the X tests
force every diagonal entry to be equal.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces

open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
open CriticalDepth.FaultCircuitSupport CriticalDepth.FaultNativeModel
open CriticalDepth.Arithmetic Matrix

variable {n : ℕ}

open CriticalDepth.CSSMonomial

private theorem scalar_of_commuting_site_paulis (M : Operator (QubitBasis n))
    (h : ∀ i : Fin n, ∀ P : SinglePauli,
      M * pauliMatrix 0 (singleSitePauli i P) = pauliMatrix 0 (singleSitePauli i P) * M) :
    ∃ c : ℂ, M = c • (1 : Operator (QubitBasis n)) := by
  classical
  let a (x : QubitBasis n) := M x x
  have hdiag : M = diagonal a := by
    ext x y
    by_cases hxy : x = y
    · subst y
      exact (diagonal_apply_eq a _).symm
    rw [diagonal_apply_ne _ hxy]
    by_contra hm
    apply hxy
    funext i
    have hz := h i .Z
    rw [singleSitePauli_z_eq_diagonal] at hz
    have he := congrFun (congrFun hz x) y
    rw [mul_diagonal, diagonal_mul, mul_comm (M x y)] at he
    have hs := mul_right_cancel₀ hm he
    have hinj : ∀ v w : Fin 2, (if w = 0 then (1 : ℂ) else -1) =
        (if v = 0 then 1 else -1) → v = w := by
      intro v w
      fin_cases v <;> fin_cases w <;> norm_num
    exact hinj _ _ hs
  let e := binaryWordEquiv n
  have hflip (i : Fin n) (x : BW n) : a (e.symm (x + coordinateWord i)) = a (e.symm x) := by
    have hx := h i .X
    rw [hdiag] at hx
    have he := congrFun (congrFun hx (e.symm (x + coordinateWord i))) (e.symm x)
    rw [diagonal_mul, mul_diagonal, pauli_singleX_binary_entry, ite_eq_left rfl,
      mul_one, one_mul] at he
    exact he
  have hsum (S : Finset (Fin n)) : a (e.symm (∑ i ∈ S, coordinateWord i)) = a (e.symm 0) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.sum_insert hi, add_comm, hflip, ih]
  have hconst (x : QubitBasis n) : a x = a (e.symm 0) := by
    have h' := hsum (binaryWordSupport (e x))
    rwa [show (∑ i ∈ binaryWordSupport (e x), coordinateWord i) = e x from
      sum_basis_on_binaryWordSupport (e x), Equiv.symm_apply_apply] at h'
  refine ⟨a (e.symm 0), ?_⟩
  rw [hdiag]
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [hconst]
  · simp [diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

theorem undo_propagate (A E : Operator (QubitBasis n)) (ha : IsUnitary A) :
    propagate A (propagate A.conjTranspose E) = E := by
  have h : A * A.conjTranspose = 1 := ha.2
  unfold propagate
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, h,
    Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

/-- At any cut of a unitary circuit, a one-site Pauli pulls back to an
operator with a nonzero entry between opposite parity sectors. -/
theorem exists_site_probe_parity (p : BW n) (hp : 0 < wordWeight p)
    (A : Operator (QubitBasis n)) (ha : IsUnitary A) :
    ∃ (k : Fin n) (P : SinglePauli) (x y : BW n),
      dotProduct p x ≠ dotProduct p y ∧
        propagate A.conjTranspose (pauliMatrix 0 (singleSitePauli k P))
          ((binaryWordEquiv n).symm x) ((binaryWordEquiv n).symm y) ≠ 0 := by
  classical
  let e := binaryWordEquiv n
  let f (x : QubitBasis n) : ℂ := if dotProduct p (e x) = 0 then 1 else 0
  let D : Operator (QubitBasis n) := diagonal f
  by_contra! hall
  have hcomm (k : Fin n) (P : SinglePauli) :
      propagate A D * pauliMatrix 0 (singleSitePauli k P) =
        pauliMatrix 0 (singleSitePauli k P) * propagate A D := by
    let E := pauliMatrix 0 (singleSitePauli k P)
    let O := propagate A.conjTranspose E
    have hdo : D * O = O * D := by
      ext x y
      unfold D
      rw [diagonal_mul, mul_diagonal]
      by_cases hxy : dotProduct p (e x) = dotProduct p (e y)
      · simp only [f, hxy, mul_comm]
      · have hz : O x y = 0 := by
          have hh := hall k P (e x) (e y) hxy
          rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hh
        rw [hz,mul_zero,zero_mul]
    have he := congrArg (propagate A) hdo
    rw [CriticalDepth.FaultHistoryGeometry.propagate_mul _ _ _ ha,
      CriticalDepth.FaultHistoryGeometry.propagate_mul _ _ _ ha,
      show propagate A O = E from undo_propagate A E ha] at he
    exact he
  obtain ⟨c, hc⟩ := scalar_of_commuting_site_paulis _ hcomm
  have hd : D = c • (1 : Operator (QubitBasis n)) := by
    have hu : A.conjTranspose * A = 1 := ha.1
    have he := congrArg (fun M : Operator (QubitBasis n) => A.conjTranspose * M * A) hc
    change A.conjTranspose * (A * D * A.conjTranspose) * A =
      A.conjTranspose * (c • (1 : Operator (QubitBasis n))) * A at he
    rwa [← Matrix.mul_assoc A.conjTranspose, ← Matrix.mul_assoc A.conjTranspose, hu,
      Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hu] at he
  have hc' (x : BW n) : (if dotProduct p x = 0 then (1 : ℂ) else 0) = c := by
    have he := congrFun (congrFun hd (e.symm x)) (e.symm x)
    simpa [D,f] using he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (binaryWordSupport p).card by
    simpa [binaryWordSupport,wordWeight] using hp)
  have hpi : p i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hn := (hc' 0).trans (hc' (Pi.single i 1)).symm
  simp [hpi] at hn

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
