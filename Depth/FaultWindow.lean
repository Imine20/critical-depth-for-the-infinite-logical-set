module

public import Depth.DetectedImage
public import Depth.FaultCircuitSupport

/-!
# Detectable Pauli faults and the positions of undetectable faults

A nonempty Pauli support excludes the identity. A gate location is recorded
by its layer split and slot. The inequality uses the actual number of layers.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix ReviewV2 FaultCircuitSupport
open scoped Kronecker
set_option maxHeartbeats 1500000

variable {n K q h d : ℕ}

def PassesPaulis (V : Matrix (QubitBasis n) (Fin K × Fin 1) ℂ) (L : QLayers n q h) : Prop :=
  ∀ (a : List (Fin h)) (i : Fin h) (b : List (Fin h)), List.finRange h = a ++ i :: b →
    ∀ (j : Fin n) (p : Fin n → SinglePauli), (pauliSupport p).Nonempty →
      pauliSupport p ⊆ (L i).support j →
      IsScalar (V.conjTranspose * propagate (layerSequenceEval (b.map L)) (pauliMatrix 0 p) * V)

variable (C : Code n (fun _ => 2) K 1) (L : QLayers n q h)

theorem passesPaulis_iff : PassesPaulis C.encoding L ↔ SafeLayers C.encoding L := by
  constructor
  · intro hp a i b hx j O hO
    let S := (L i).support j
    let U := layerSequenceEval (b.map L)
    have tests (p : S → SinglePauli) :
        IsScalar (C.encoding.conjTranspose * (U * localEmbed S (tensorPauli p) *
          U.conjTranspose) * C.encoding) := by
      rw [← pauliMatrix_extendLocalPauli_eq_localEmbed]
      let w := extendLocalPauli S p
      by_cases hw : (pauliSupport w).Nonempty
      · exact hp a i b hx j w hw (pauliSupport_subset_of_outside_identity S w
          (by intro l hl; simp [w, extendLocalPauli, hl]))
      · have hsup := pauliMatrix_supportedOn_pauliSupport w
        rw [Finset.not_nonempty_iff_eq_empty.mp hw] at hsup
        obtain ⟨z,hz⟩ := scalar_of_supportedOn_empty hsup
        have hu : U * U.conjTranspose = 1 := (layerSequenceEval_isUnitary _).2
        refine ⟨z, ?_⟩
        unfold w at hz
        rw [hz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, C.isometry]
    obtain ⟨A,rfl⟩ := hO
    have hA : A ∈ pauliTensorSpan S := by rw [tensorPauli_span_eq_top]; trivial
    change IsScalar (C.encoding.conjTranspose *
      (U * localEmbedLinearMap S A * U.conjTranspose) * C.encoding)
    induction hA using Submodule.span_induction with
    | mem X h => obtain ⟨p,rfl⟩ := h; exact tests p
    | zero => exact ⟨0, by simp⟩
    | add X Y _ _ hx hy =>
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      exact ⟨x+y, by rw [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.add_mul, hx, hy, add_smul]⟩
    | smul z X _ hx =>
      obtain ⟨x,hx⟩ := hx
      exact ⟨z*x, by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hx, smul_smul]⟩
  · intro h a i b hx j p _ hs
    exact h a i b hx j _ ((pauliMatrix_supportedOn_pauliSupport p).mono hs)

def pauliSafeImage (V : Matrix (QubitBasis n) (Fin K × Fin 1) ℂ) (q h : ℕ) :
    Set (PU (Fin K)) :=
  {x | ∃ r : ℕ, r ≤ h ∧ ∃ L : QLayers n q r, PassesPaulis V L ∧
     ∃ W : Matrix.unitaryGroup (Fin K) ℂ, ∃ Z : Matrix.unitaryGroup (Fin 1) ℂ,
       circuitEval L * V = V * (W.val ⊗ₖ Z.val) ∧ projectiveMk (Fin K) W = x}

theorem pauliSafe_finite (hK : 2 ≤ K) (q h : ℕ) :
    (pauliSafeImage C.encoding q h).Finite := by
  apply (detectedImage_finite C hK q h).subset
  rintro x ⟨r,hr,c,hc,hw⟩
  exact ⟨r,hr,c,(passesPaulis_iff C c).mp hc,hw⟩

theorem subspace_scalar {A : Operator (QubitBasis n)} (ha : GaugeOnly C A) :
    IsScalar (C.encoding.conjTranspose * A * C.encoding) := by
  obtain ⟨M,hm⟩ := ha
  refine ⟨M 0 0, hm.trans ?_⟩
  ext ⟨i,u⟩ ⟨j,v⟩
  have hu : u = 0 := Subsingleton.elim _ _
  have hv : v = 0 := Subsingleton.elim _ _
  subst u
  subst v
  simp [Matrix.kronecker_apply, Matrix.one_apply, mul_comm]

/-- A failed test forces both light cones to reach the code distance. -/
theorem single_fault_window (hq : 2 ≤ q) (hD : DetectsBelow C d)
    (W : Operator (Fin K)) (hW : Implements C (circuitEval L) W)
    (a : List (Fin h)) (i : Fin h) (b : List (Fin h)) (hx : List.finRange h = a ++ i :: b)
    (j : Fin n) (P : Operator (QubitBasis n)) (hp : SupportedOn P ((L i).support j))
    (hb : ¬ IsScalar (C.encoding.conjTranspose *
      propagate (layerSequenceEval (b.map L)) P * C.encoding)) :
    Nat.clog q d ≤ a.length + 1 ∧ a.length + 1 ≤ h - Nat.clog q d + 1 ∧
      (h = 2 * Nat.clog q d - 1 → a.length + 1 = Nat.clog q d) := by
  have hlen := congrArg List.length hx
  simp only [List.length_finRange, List.length_append, List.length_cons] at hlen
  let A := propagate (layerSequenceEval (b.map L)) P
  let U := circuitEval L
  have hEval : U = layerSequenceEval (a.map L ++ L i :: b.map L) := by
    have he : U = layerSequenceEval ((List.finRange h).map L) := by
      rw [layerSequenceEval_eq_reverse_prod, List.map_map]
      simp only [U, circuitEval, List.ofFn_eq_map, Function.comp_def]
    rw [he,hx,List.map_append,List.map_cons]
  have hq' : 1 < q := by omega
  have hout : Nat.clog q d ≤ b.length + 1 := by
    by_contra! hlt
    obtain ⟨hs,hc⟩ := outputInsertionCone (L i) (b.map L) j P hp (by omega)
    rw [List.length_map] at hc
    exact hb (subspace_scalar C (hD _ (hc.trans_lt
      ((Nat.lt_clog_iff_pow_lt hq').mp hlt)) _ hs))
  have hin : Nat.clog q d ≤ a.length + 1 := by
    by_contra! hlt
    obtain ⟨hs,hc⟩ := inputInsertionCone (a.map L) (L i) j P hp (by omega)
    rw [List.length_map] at hc
    obtain ⟨N,hN⟩ := hD _ (hc.trans_lt ((Nat.lt_clog_iff_pow_lt hq').mp hlt)) _ hs
    have hframe : C.encoding.conjTranspose * U.conjTranspose * A * U * C.encoding =
        (1 : Operator (Fin K)) ⊗ₖ N := by
      rw [← pullbackOutputInsertion, ← hEval] at hN
      simpa only [A, propagate, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hN
    obtain ⟨hw,Z,hz,he⟩ := hW
    have hu := point_circuitEval_isUnitary L
    apply hb
    apply subspace_scalar
    exact ⟨Z * N * Z.conjTranspose, algebraic_gauge_frame_transfer
      C.encoding.conjTranspose C.encoding U U.conjTranspose A W W.conjTranspose
      Z Z.conjTranspose N hu.2 hu.1 hw.2 hw.1 hz.2 hz.1 he
      (point_encoded_dual C L W Z hw hz he) hframe⟩
  omega

end CriticalDepth.Manuscript
