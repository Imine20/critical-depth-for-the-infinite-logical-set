module

public import Depth.GaugeTrace
public import Depth.DepthBaseSynthesis

/-!
# Two-sided light cones under scalar partial-trace detection

This argument follows Appendix B. The support and coordinate-ring steps
adapt the proof in CriticalDepthMathlib at upstream commit 2011fff.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix
open scoped Kronecker
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [Algebra ℂ F]
variable {n q ℓ g d h : ℕ} {dim : Fin n → ℕ}

theorem blockInsertion_mem_traceSpace
    (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d) (hq : 1 ≤ q)
    (D : Derivation ℂ F F)
    (before : List (FieldLayer (K := F) n dim q))
    (L : FieldLayer (K := F) n dim q)
    (after : List (FieldLayer (K := F) n dim q)) (j : Fin n)
    (W Wi : Matrix (Fin ℓ) (Fin ℓ) F) (Z Zi : Matrix (Fin g) (Fin g) F)
    (hW : W * Wi = 1 ∧ Wi * W = 1) (hZ : Z * Zi = 1 ∧ Zi * Z = 1)
    (hencoded : fieldLayerSequenceEval (before ++ L :: after) *
      C.encoding.map (algebraMap ℂ F) =
      C.encoding.map (algebraMap ℂ F) * (W ⊗ₖ Z))
    (hdual : C.encoding.conjTranspose.map (algebraMap ℂ F) *
      fieldLayerSequenceEval (before ++ L :: after) =
      (W ⊗ₖ Z) * C.encoding.conjTranspose.map (algebraMap ℂ F))
    (hshort : q ^ (after.length + 1) < d ∨ q ^ (before.length + 1) < d) :
    fieldLayerSequenceEval after *
      (matrixDerivation D (L.gate j).1 * (L.gate j).2) *
        fieldLayerSequenceInv after ∈ traceSpace (F := F) C := by
  let S := L.layout.support j
  let O := matrixDerivation D (L.gate j).1 * (L.gate j).2
  let H := fieldLayerSequenceEval after * O * fieldLayerSequenceInv after
  change H ∈ traceSpace (F := F) C
  rcases hshort with hforward | hbackward
  · have hcard : (fieldLayerSequenceCone after S).card < d := by
      calc
        (fieldLayerSequenceCone after S).card ≤ q ^ after.length * S.card :=
          fieldLayerSequenceCone_card_le after S hq
        _ ≤ q ^ after.length * q := Nat.mul_le_mul_left _ (L.layout.arity j)
        _ = q ^ (after.length + 1) := (pow_succ q after.length).symm
        _ < d := hforward
    exact traceSpace_of_support C hDetect _ hcard
      (fieldLayerSequence_conjugate_mem after S (L.logarithmic_gate_mem D j))
  · have hcard : (fieldLayerSequenceBackwardCone before S).card < d := by
      calc
        (fieldLayerSequenceBackwardCone before S).card ≤ q ^ before.length * S.card :=
          fieldLayerSequenceBackwardCone_card_le before S hq
        _ ≤ q ^ before.length * q := Nat.mul_le_mul_left _ (L.layout.arity j)
        _ = q ^ (before.length + 1) := (pow_succ q before.length).symm
        _ < d := hbackward
    have hlocal : L.evalInv * O * L.eval ∈ supportedSpan (K := F) S :=
      L.backward_conjugated_logarithmic_gate_mem D j
    have hb : fieldLayerSequenceInv before * (L.evalInv * O * L.eval) *
        fieldLayerSequenceEval before ∈ traceSpace (F := F) C :=
      traceSpace_of_support C hDetect _ hcard
        (fieldLayerSequence_inverse_conjugate_mem before S hlocal)
    obtain ⟨z, hz⟩ := hb
    let E := C.encoding.conjTranspose.map (algebraMap ℂ F)
    let V := C.encoding.map (algebraMap ℂ F)
    let U := fieldLayerSequenceEval (before ++ L :: after)
    let Ui := fieldLayerSequenceInv (before ++ L :: after)
    have ha := fieldLayerSequence_mutual_inverse after
    have hu := fieldLayerSequence_mutual_inverse (before ++ L :: after)
    have hframe : gaugeTr (E * Ui * H * U * V) = z • (1 : Matrix (Fin ℓ) (Fin ℓ) F) := by
      have e : E * Ui * H * U * V =
          E * (fieldLayerSequenceInv before * (L.evalInv * O * L.eval) *
            fieldLayerSequenceEval before) * V := by
        calc
          _ = E * (fieldLayerSequenceInv before * L.evalInv *
            (fieldLayerSequenceInv after * fieldLayerSequenceEval after) * O *
            (fieldLayerSequenceInv after * fieldLayerSequenceEval after) *
            L.eval * fieldLayerSequenceEval before) * V := by
              simp only [U, Ui, H, fieldLayerSequenceEval_append, fieldLayerSequenceInv_append,
                fieldLayerSequenceEval, fieldLayerSequenceInv, Matrix.mul_assoc]
          _ = _ := by simp only [ha.2, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      rw [e]
      exact hz
    have ht : (W ⊗ₖ Z) * (Wi ⊗ₖ Zi) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hW.1, hZ.1, Matrix.one_kronecker_one]
    have hti : (Wi ⊗ₖ Zi) * (W ⊗ₖ Z) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hW.2, hZ.2, Matrix.one_kronecker_one]
    refine ⟨z, ?_⟩
    change gaugeTr (E * H * V) = _
    rw [algebraic_forward_of_backward_frame E V U Ui H (W ⊗ₖ Z) (Wi ⊗ₖ Zi)
      hu.1 hu.2 ht hti hencoded hdual, gaugeTr_covariant W Wi Z Zi _ hZ.2, hframe,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW.1]

theorem fieldLayerSequence_derivative_mem_traceSpace
    (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d) (hq : 1 ≤ q)
    (D : Derivation ℂ F F) (layers : List (FieldLayer (K := F) n dim q))
    (W Wi : Matrix (Fin ℓ) (Fin ℓ) F) (Z Zi : Matrix (Fin g) (Fin g) F)
    (hW : W * Wi = 1 ∧ Wi * W = 1) (hZ : Z * Zi = 1 ∧ Zi * Z = 1)
    (hencoded : fieldLayerSequenceEval layers * C.encoding.map (algebraMap ℂ F) =
      C.encoding.map (algebraMap ℂ F) * (W ⊗ₖ Z))
    (hdual : C.encoding.conjTranspose.map (algebraMap ℂ F) * fieldLayerSequenceEval layers =
      (W ⊗ₖ Z) * C.encoding.conjTranspose.map (algebraMap ℂ F))
    (hshort : ∀ before L after, layers = before ++ L :: after →
      q ^ (after.length + 1) < d ∨ q ^ (before.length + 1) < d) :
    matrixDerivation D (fieldLayerSequenceEval layers) * fieldLayerSequenceInv layers ∈
      traceSpace (F := F) C := by
  rw [fieldLayerSequence_logarithmic_derivative_eq_sum]
  apply (traceSpace (F := F) C).sum_mem
  intro r _
  apply (traceSpace (F := F) C).sum_mem
  intro j _
  obtain ⟨before, L, after, heq, hins⟩ := layerGateInsertionAt_exists_split D layers r j
  rw [hins]
  apply blockInsertion_mem_traceSpace C hDetect hq D before L after j W Wi Z Zi hW hZ
  · simpa only [heq] using hencoded
  · simpa only [heq] using hdual
  · exact hshort before L after heq

theorem trace_circuitPoint_projective_derivation_zero
    (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (L : Fin h → Layer n dim q)
    {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂)
    (D : Derivation ℂ 𝕂 𝕂) :
    ∀ a b c e : Fin ℓ,
      D (solutionLogical C (layoutSupport L) ψ false a b *
        solutionLogical C (layoutSupport L) ψ true c e) = 0 := by
  letI : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  let layers := List.ofFn (solutionFieldLayer C L ψ)
  let W := solutionLogical C (layoutSupport L) ψ false
  let Wi := solutionLogical C (layoutSupport L) ψ true
  let Z := solutionGauge C (layoutSupport L) ψ false
  let Zi := solutionGauge C (layoutSupport L) ψ true
  let E := C.encoding.conjTranspose.map (algebraMap ℂ 𝕂)
  let V := C.encoding.map (algebraMap ℂ 𝕂)
  have hW : W * Wi = 1 ∧ Wi * W = 1 := solutionLogical_inverse C (layoutSupport L) ψ
  have hZ : Z * Zi = 1 ∧ Zi * Z = 1 := solutionGauge_inverse C (layoutSupport L) ψ
  have hencoded : fieldLayerSequenceEval layers * V = V * (W ⊗ₖ Z) := by
    simpa only [layers, V, W, Z, solutionTotal_eq_fieldLayerSequence] using
      solution_encoding C (layoutSupport L) ψ
  have hdual : E * fieldLayerSequenceEval layers = (W ⊗ₖ Z) * E := by
    simpa only [layers, E, W, Z, solutionTotal_eq_fieldLayerSequence] using
      solution_encoding_dual C (layoutSupport L) ψ
  have hshort : ∀ before M after, layers = before ++ M :: after →
      q ^ (after.length + 1) < d ∨ q ^ (before.length + 1) < d := by
    intro before M after heq
    have hlen := congrArg List.length heq
    simp only [layers, List.length_ofFn, List.length_append, List.length_cons] at hlen
    apply theoremOne_split_short q d h before.length after.length hq hcone
    omega
  have hcompression := fieldLayerSequence_derivative_mem_traceSpace
    C hDetect hq D layers W Wi Z Zi hW hZ hencoded hdual hshort
  obtain ⟨M, hM⟩ := hcompression
  have hEV : E * V = 1 := solution_encoding_isometry (𝕂 := 𝕂) C
  have hE : matrixDerivation D E = 0 := matrixDerivation_constant D _
  have hV : matrixDerivation D V = 0 := matrixDerivation_constant D _
  have hU := fieldLayerSequence_mutual_inverse layers
  have e := encoded_logarithmic_generator D E V
    (fieldLayerSequenceEval layers) (fieldLayerSequenceInv layers) W Wi Z Zi
    hEV hE hV hU.1 hU.2 hW.1 hW.2 hZ.1 hZ.2 hencoded hdual
  letI : CharZero 𝕂 := charZero_of_injective_algebraMap (algebraMap ℂ 𝕂).injective
  change gaugeTr (E * _ * V) = _ at hM
  rw [e] at hM
  obtain ⟨u, hu⟩ := trace_generator_scalar hg _ _ M hM
  have hw := matrixDerivation_of_scalar_logarithmic_derivative D W Wi u hW.2 hu
  have hi := matrixDerivation_inverse_of_scalar_derivative D W Wi u hW.1 hW.2 hw
  exact projective_coordinates_derivation_zero_of_scalar_derivatives D W Wi u hw hi

theorem trace_circuitConjugationCoordinates_range_finite
    (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (L : Fin h → Layer n dim q) :
    (Set.range (circuitConjugationCoordinates (𝕂 := ℂ) C (layoutSupport L))).Finite := by
  let R := CircuitCoordinateRing (C := C) (support := layoutSupport L)
  let coords : LogicalCoordinateIndex ℓ → R := circuitLogicalCoordinate C (layoutSupport L)
  have hflat : (Set.range fun ψ : R →ₐ[ℂ] ℂ => fun i => ψ (coords i)).Finite := by
    apply evaluation_image_finite_of_all_field_derivations ℂ R coords
    intro 𝕂 _ _ ψ i D
    rcases i with ⟨⟨a, e⟩, ⟨b, c⟩⟩
    change D (circuitPointMap C (layoutSupport L) ψ
      (logicalPolynomial (layoutSupport L) false a b *
        logicalPolynomial (layoutSupport L) true c e)) = 0
    rw [map_mul]
    exact trace_circuitPoint_projective_derivation_zero C hDetect hg hq hcone L ψ D a b c e
  let unflatten : (LogicalCoordinateIndex ℓ → ℂ) → Operator (Fin ℓ × Fin ℓ) :=
    fun f p r => f (p, r)
  apply (hflat.image unflatten).subset
  rintro A ⟨ψ, rfl⟩
  exact ⟨(fun i => ψ (coords i)), ⟨ψ, rfl⟩, rfl⟩

theorem trace_supportLogicalMatrices_projective_finite
    (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d) (hℓ : 2 ≤ ℓ) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (support : GateIndex n h → Finset (Fin n)) :
    (projectiveClass '' supportLogicalMatrices C q support).Finite := by
  classical
  letI : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  apply finite_projectiveImage_of_finite_conjugationCoordinates
    (supportLogicalMatrices C q support)
  · rintro W ⟨L, _hSupport, hImpl⟩
    exact hImpl.1
  · by_cases hreal : ∃ L : Circuit n dim q h, layoutSupport L = support
    · obtain ⟨L₀, rfl⟩ := hreal
      apply (trace_circuitConjugationCoordinates_range_finite C hDetect hg hq hcone L₀).subset
      rintro A ⟨W, hW, rfl⟩
      obtain ⟨L, hSupport, hImpl⟩ := hW
      obtain ⟨hWU, Z, hZU, hencoded⟩ := hImpl
      rw [← hSupport]
      exact ⟨actualCircuitPoint C L W Z hWU hZU hencoded,
        circuitConjugationCoordinates_actualCircuitPoint C L W Z hWU hZU hencoded⟩
    · apply (Set.finite_empty : (∅ : Set (Operator (Fin ℓ × Fin ℓ))).Finite).subset
      rintro A ⟨W, ⟨L, hSupport, _hImpl⟩, _hA⟩
      exact False.elim (hreal ⟨L, hSupport⟩)

/-- Finiteness for every support arrangement under the numerical cone
criterion, including arbitrary finite unary depth. -/
theorem trace_logicalImage_finite_of_cone
    (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d) (hℓ : 2 ≤ ℓ) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d) :
    (logicalImage C q h).Finite := by
  classical
  have hEach : ∀ support : GateIndex n h → Finset (Fin n),
      (projectiveClass '' supportLogicalMatrices C q support).Finite :=
    trace_supportLogicalMatrices_projective_finite C hDetect hℓ hg hq hcone
  have hUnion :
      (⋃ support : GateIndex n h → Finset (Fin n),
        projectiveClass '' supportLogicalMatrices C q support).Finite :=
    Set.finite_iUnion hEach
  apply hUnion.subset
  rintro a ⟨L, W, hImpl, rfl⟩
  apply Set.mem_iUnion.mpr
  exact ⟨layoutSupport L, W, ⟨L, rfl, hImpl⟩, rfl⟩


theorem trace_budget_finite (C : Code n dim ℓ g) (hDetect : TraceDetectsBelow C d)
    (hℓ : 2 ≤ ℓ) (hg : 1 ≤ g) (hq : 2 ≤ q) (hb : h < Arithmetic.criticalDepth q d) :
    (arbitraryLogicalImageAtMost C q h).Finite := by
  apply arbitraryLogicalImageAtMost_finite_of_exact
  intro r hr
  apply arbitraryLogicalImage_finite_of_logicalImage_finite C hℓ hg
  exact trace_logicalImage_finite_of_cone C hDetect hℓ hg (by omega)
    ((Arithmetic.below_threshold_iff q d r hq).mp (hr.trans_lt hb))

end CriticalDepth.Manuscript
