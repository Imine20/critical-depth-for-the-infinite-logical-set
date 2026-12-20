module

public import Depth.FaultEquations
public import Depth.CriticalDepthMathlib

/-!
# Finiteness without any depth bound on a detectable layout

We quotient the circuit coordinate ring by the single-fault equations.
On each field-valued point the logarithmic derivative of a gate belongs
to the linear extension of its local operator space. Thus every insertion
has scalar compression regardless of the number of layers after the gate.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix ReviewV2
open scoped Kronecker
set_option maxHeartbeats 2000000

variable {n K q h : ℕ} (C : Code n (fun _ => 2) K 1)
variable (L : QLayers n q h) (k : Fin K × Fin 1)
variable {F : Type} [Field F] [Algebra ℂ F]
variable (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] F)

theorem detected_derivative (hv : faultIdeal C (layoutSupport L) k ≤ RingHom.ker ψ)
    (D : Derivation ℂ F F) :
    let layers := List.ofFn (solutionFieldLayer C L ψ)
    matrixDerivation D (fieldLayerSequenceEval layers) * fieldLayerSequenceInv layers ∈
      gaugeOnlySubmodule (K := F) C := by
  intro layers
  rw [fieldLayerSequence_logarithmic_derivative_eq_sum]
  apply (gaugeOnlySubmodule (K := F) C).sum_mem
  intro r _
  apply (gaugeOnlySubmodule (K := F) C).sum_mem
  intro j _
  obtain ⟨B, M, A, he, hins⟩ := layerGateInsertionAt_exists_split D layers r j
  rw [hins]
  have hlocal := M.logarithmic_gate_mem D j
  generalize matrixDerivation D (M.gate j).1 * (M.gate j).2 = X at hlocal ⊢
  unfold layers at he
  rw [List.ofFn_eq_map] at he
  obtain ⟨a, tail, hsplit, _, ht⟩ := List.map_eq_append_iff.mp he
  obtain ⟨i, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp ht
  induction hlocal using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨P, hp, rfl⟩ := hx
    obtain ⟨z, hz⟩ := safe_field_scalar C L ψ k hv a i b hsplit j P hp
    refine ⟨z • (1 : Matrix (Fin 1) (Fin 1) F), ?_⟩
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    exact hz
  | zero =>
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact Submodule.zero_mem _
  | add X Y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  | smul z X _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ z hx

theorem detected_coordinates (hv : faultIdeal C (layoutSupport L) k ≤ RingHom.ker ψ)
    (D : Derivation ℂ F F) (i : LogicalCoordinateIndex K) :
    D (ψ (circuitLogicalCoordinate C (layoutSupport L) i)) = 0 := by
  let layers := List.ofFn (solutionFieldLayer C L ψ)
  let W := solutionLogical C (layoutSupport L) ψ false
  let Wi := solutionLogical C (layoutSupport L) ψ true
  let Z := solutionGauge C (layoutSupport L) ψ false
  let Zi := solutionGauge C (layoutSupport L) ψ true
  let E := C.encoding.conjTranspose.map (algebraMap ℂ F)
  let V := C.encoding.map (algebraMap ℂ F)
  have hW := solutionLogical_inverse C (layoutSupport L) ψ
  have hZ := solutionGauge_inverse C (layoutSupport L) ψ
  have he : fieldLayerSequenceEval layers * V = V * (W ⊗ₖ Z) := by
    simpa only [layers, V, W, Z, solutionTotal_eq_fieldLayerSequence] using
      solution_encoding C (layoutSupport L) ψ
  have hd : E * fieldLayerSequenceEval layers = (W ⊗ₖ Z) * E := by
    simpa only [layers, E, W, Z, solutionTotal_eq_fieldLayerSequence] using
      solution_encoding_dual C (layoutSupport L) ψ
  have hu := fieldLayerSequence_mutual_inverse layers
  obtain ⟨M,hM⟩ := detected_derivative C L k ψ hv D
  rcases i with ⟨⟨a,e⟩,⟨b,c⟩⟩
  change D (circuitConjugationCoordinates C (layoutSupport L) ψ (a,e) (b,c)) = 0
  rw [circuitConjugationCoordinates_apply]
  exact encoded_projective_coordinates_derivation_zero D E V
    (fieldLayerSequenceEval layers) (fieldLayerSequenceInv layers) W Wi Z Zi M
    (solution_encoding_isometry C) (matrixDerivation_constant D _) (matrixDerivation_constant D _)
    hu.1 hu.2 hW.1 hW.2 hZ.1 hZ.2 he hd hM a b c e

def safeMatrices (s : GateIndex n h → Finset (Fin n)) (q : ℕ) : Set (Operator (Fin K)) :=
  {W | ∃ L : QLayers n q h, layoutSupport L = s ∧ SafeLayers C.encoding L ∧
    Implements C (circuitEval L) W}

theorem safe_layout_finite (hK : 2 ≤ K) (q : ℕ)
    (s : GateIndex n h → Finset (Fin n)) :
    (projectiveClass '' safeMatrices C s q).Finite := by
  classical
  let k : Fin K × Fin 1 := (⟨0, by omega⟩,0)
  letI : Nonempty (Fin K) := ⟨k.1⟩
  apply finite_projectiveImage_of_finite_conjugationCoordinates
  · rintro W ⟨L, _, _, hW⟩
    exact hW.1
  by_cases ex : ∃ L : QLayers n q h, layoutSupport L = s
  · obtain ⟨L, rfl⟩ := ex
    let R := CircuitCoordinateRing (C := C) (support := layoutSupport L)
    let I : Ideal R := faultIdeal C (layoutSupport L) k
    let π := Ideal.Quotient.mkₐ ℂ I
    let f : LogicalCoordinateIndex K → R ⧸ I :=
      fun i => π (circuitLogicalCoordinate C (layoutSupport L) i)
    have hf : (Set.range fun φ : (R ⧸ I) →ₐ[ℂ] ℂ => fun i => φ (f i)).Finite := by
      apply evaluation_image_finite_of_all_field_derivations ℂ (R ⧸ I) f
      intro F _ _ φ i D
      apply detected_coordinates C L k (φ.comp π) _ D i
      intro x hx
      change φ (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    let unflatten : (LogicalCoordinateIndex K → ℂ) → Operator (Fin K × Fin K) :=
      fun u x y => u (x,y)
    apply (hf.image unflatten).subset
    rintro _ ⟨W, ⟨L', hl, hs, hw, Z, hz, he⟩, rfl⟩
    have mem (A : QLayers n q h) (ha : SafeLayers C.encoding A)
        (he' : circuitEval A * C.encoding = C.encoding * (W ⊗ₖ Z)) :
        ∃ φ : (CircuitCoordinateRing (C := C) (support := layoutSupport A) ⧸
          faultIdeal C (layoutSupport A) k) →ₐ[ℂ] ℂ,
          unflatten (fun i => φ (Ideal.Quotient.mk (faultIdeal C (layoutSupport A) k)
            (circuitLogicalCoordinate C (layoutSupport A) i))) = conjugationCoordinates W := by
      let point := actualCircuitPoint C A W Z hw hz he'
      have van := actual_safe_vanishes C A k ha W Z hw hz he'
      refine ⟨Ideal.Quotient.liftₐ _ point van, ?_⟩
      rw [← circuitConjugationCoordinates_actualCircuitPoint C A W Z hw hz he']
      ext x y
      exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ point van)
        (circuitLogicalCoordinate C (layoutSupport A) (x,y))
    have m := mem L' hs he
    rw [hl] at m
    obtain ⟨φ,hφ⟩ := m
    exact ⟨_, ⟨φ,rfl⟩, hφ⟩
  · apply (Set.finite_empty : (∅ : Set (Operator (Fin K × Fin K))).Finite).subset
    rintro _ ⟨_, ⟨L, hl, _⟩, _⟩
    exact (ex ⟨L,hl⟩).elim

/-- The bounded-depth image with a detection test at each gate slot. -/
def detectedImage (V : Matrix (QubitBasis n) (Fin K × Fin 1) ℂ) (q h : ℕ) :
    Set (PU (Fin K)) :=
  {x | ∃ r : ℕ, r ≤ h ∧ ∃ L : QLayers n q r, SafeLayers V L ∧
     ∃ W : Matrix.unitaryGroup (Fin K) ℂ, ∃ Z : Matrix.unitaryGroup (Fin 1) ℂ,
       circuitEval L * V = V * (W.val ⊗ₖ Z.val) ∧ projectiveMk (Fin K) W = x}

theorem detectedImage_finite (hK : 2 ≤ K) (q h : ℕ) :
    (detectedImage C.encoding q h).Finite := by
  have hf : (⋃ r : Fin (h+1), ⋃ s : GateIndex n r.val → Finset (Fin n),
      projectiveClass '' safeMatrices C s q).Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion (safe_layout_finite C hK q)
  apply (hf.preimage (puToProjectiveOperator_injective (Fin K)).injOn).subset
  rintro _ ⟨r, hr, L, hs, W, Z, he, rfl⟩
  rw [Set.mem_preimage, puToProjectiveOperator_mk]
  apply Set.mem_iUnion.mpr
  refine ⟨⟨r, by omega⟩, Set.mem_iUnion.mpr ⟨layoutSupport L, W.val, ?_, rfl⟩⟩
  exact ⟨L, rfl, hs, ⟨W.2.1, W.2.2⟩, Z.val, ⟨Z.2.1, Z.2.2⟩, he⟩

theorem detectedImage_countable (hK : 2 ≤ K) (q : ℕ) :
    (⋃ h : ℕ, detectedImage C.encoding q h).Countable :=
  Set.countable_iUnion fun h => (detectedImage_finite C hK q h).countable

end CriticalDepth.Manuscript
