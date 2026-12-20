module

public import Depth.DepthBaseSynthesis

/-!
# Polynomial equations for single-fault detection

For a layer split and a gate slot, insert a test operator after the layer.
Gates in that layer have disjoint supports. The suffix inverse uses the
independent inverse variables of the circuit presentation, so its entries
remain polynomial even at nonunitary algebraic points.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix
open scoped Kronecker
set_option maxHeartbeats 1500000

variable {n K q h : ℕ}

abbrev QLayers (n q h : ℕ) := Circuit n (fun _ => 2) q h

def SafeLayers (V : Matrix (QubitBasis n) (Fin K × Fin 1) ℂ) (L : QLayers n q h) : Prop :=
  ∀ (a : List (Fin h)) (i : Fin h) (b : List (Fin h)), List.finRange h = a ++ i :: b →
    ∀ (j : Fin n) (P : Operator (QubitBasis n)), SupportedOn P ((L i).support j) →
      let U := layerSequenceEval (b.map L)
      IsScalar (V.conjTranspose * (U * P * U.conjTranspose) * V)

variable (C : Code n (fun _ => 2) K 1)
variable (s : GateIndex n h → Finset (Fin n))

abbrev FaultPoly (K : ℕ) := CircuitPolynomial (dim := fun _ => 2) (K := K) (g := 1) s

def postPoly (K : ℕ) : List (Fin h) → Matrix (QubitBasis n) (QubitBasis n) (FaultPoly s K)
  | [] => 1
  | i :: b => postPoly K b *
      (List.ofFn fun j => physicalGatePolynomial s (i,j) false).reverse.prod

def prePoly (K : ℕ) : List (Fin h) → Matrix (QubitBasis n) (QubitBasis n) (FaultPoly s K)
  | [] => 1
  | i :: b => (List.ofFn fun j => physicalGatePolynomial s (i,j) true).prod * prePoly K b

def faultMatrix (b : List (Fin h)) (P : Operator (QubitBasis n)) :
    Matrix (Fin K × Fin 1) (Fin K × Fin 1) (FaultPoly s K) :=
  C.encoding.conjTranspose.map (algebraMap ℂ (FaultPoly s K)) *
    (postPoly s K b * P.map (algebraMap ℂ (FaultPoly s K)) * prePoly s K b) *
      C.encoding.map (algebraMap ℂ (FaultPoly s K))

/-- Each matrix must equal its reference diagonal entry times the identity. -/
def faultRelations (k : Fin K × Fin 1) : Set (CircuitCoordinateRing (C := C) (support := s)) :=
  {x | ∃ (a : List (Fin h)) (i : Fin h) (b : List (Fin h)), List.finRange h = a ++ i :: b ∧
    ∃ (j : Fin n) (P : Operator (QubitBasis n)), SupportedOn P (s (i,j)) ∧
      ∃ r t : Fin K × Fin 1, x = Ideal.Quotient.mk (circuitIdeal s C)
        (faultMatrix C s b P r t - if r = t then faultMatrix C s b P k k else 0)}

def faultIdeal (k : Fin K × Fin 1) := Ideal.span (faultRelations C s k)

variable (L : QLayers n q h)
variable {F : Type} [Field F] [Algebra ℂ F]
variable (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] F)

theorem postPoly_map (b : List (Fin h)) :
    (postPoly (layoutSupport L) K b).map (circuitPointMap C (layoutSupport L) ψ) =
      fieldLayerSequenceEval (b.map (solutionFieldLayer C L ψ)) := by
  induction b with
  | nil => exact solutionMap_one _
  | cons i b ih =>
    rw [postPoly, solutionMap_mul, ih, solutionMap_list_prod, List.map_reverse,
      List.map_ofFn, List.map_cons, fieldLayerSequenceEval, solutionFieldLayer_eval]
    rfl

theorem prePoly_map (b : List (Fin h)) :
    (prePoly (layoutSupport L) K b).map (circuitPointMap C (layoutSupport L) ψ) =
      fieldLayerSequenceInv (b.map (solutionFieldLayer C L ψ)) := by
  induction b with
  | nil => exact solutionMap_one _
  | cons i b ih =>
    rw [prePoly, solutionMap_mul, ih, solutionMap_list_prod, List.map_ofFn,
      List.map_cons, fieldLayerSequenceInv, solutionFieldLayer_evalInv]
    rfl

theorem faultMatrix_map (b : List (Fin h)) (P : Operator (QubitBasis n)) :
    (faultMatrix C (layoutSupport L) b P).map (circuitPointMap C (layoutSupport L) ψ) =
      C.encoding.conjTranspose.map (algebraMap ℂ F) *
       (fieldLayerSequenceEval (b.map (solutionFieldLayer C L ψ)) *
        P.map (algebraMap ℂ F) * fieldLayerSequenceInv (b.map (solutionFieldLayer C L ψ))) *
          C.encoding.map (algebraMap ℂ F) := by
  have constant {ι κ : Type} (A : Matrix ι κ ℂ) :
      (A.map (algebraMap ℂ (FaultPoly (layoutSupport L) K))).map
        (circuitPointMap C (layoutSupport L) ψ) = A.map (algebraMap ℂ F) := by
    ext
    exact (circuitPointMap C (layoutSupport L) ψ).commutes _
  simp only [faultMatrix, solutionMap_mul, postPoly_map, prePoly_map, constant]

theorem faultMatrix_actual (W : Operator (Fin K)) (Z : Operator (Fin 1))
    (b : List (Fin h)) (P : Operator (QubitBasis n)) :
    (faultMatrix C (layoutSupport L) b P).map (actualPolynomialPoint L W Z) =
      C.encoding.conjTranspose * (layerSequenceEval (b.map L) * P *
        (layerSequenceEval (b.map L)).conjTranspose) * C.encoding := by
  have fwd : (postPoly (layoutSupport L) K b).map (actualPolynomialPoint L W Z) =
      layerSequenceEval (b.map L) := by
    induction b with
    | nil => exact solutionMap_one _
    | cons i b ih =>
      simp only [postPoly, solutionMap_mul, ih, solutionMap_list_prod, List.map_reverse,
        List.map_ofFn, Function.comp_def, point_physicalPolynomial_forward,
        List.map_cons, layerSequenceEval, Layer.eval]
  have adj (A : List (Operator (QubitBasis n))) :
      A.reverse.prod.conjTranspose = (A.map Matrix.conjTranspose).prod := by
    induction A with
    | nil => simp
    | cons M A ih => simp [List.reverse_cons, List.prod_append, Matrix.conjTranspose_mul, ih]
  have inv : (prePoly (layoutSupport L) K b).map (actualPolynomialPoint L W Z) =
      (layerSequenceEval (b.map L)).conjTranspose := by
    clear fwd
    induction b with
    | nil => simp [prePoly, layerSequenceEval]
    | cons i b ih =>
      simp only [prePoly, solutionMap_mul, ih, solutionMap_list_prod, List.map_cons,
        layerSequenceEval, Matrix.conjTranspose_mul, Layer.eval, adj, List.map_ofFn,
        Function.comp_def, point_physicalPolynomial_inverse]
  have constant {ι κ : Type} (A : Matrix ι κ ℂ) :
      (A.map (algebraMap ℂ (FaultPoly (layoutSupport L) K))).map
        (actualPolynomialPoint L W Z) = A := by
    ext
    simp
  simp only [faultMatrix, solutionMap_mul, fwd, inv, constant]

theorem actual_safe_vanishes (k : Fin K × Fin 1) (hs : SafeLayers C.encoding L)
    (W : Operator (Fin K)) (Z : Operator (Fin 1)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (he : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    faultIdeal C (layoutSupport L) k ≤ RingHom.ker (actualCircuitPoint C L W Z hW hZ he) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a, i, b, hx, j, P, hp, r, t, rfl⟩
  apply RingHom.mem_ker.mpr
  rw [actualCircuitPoint_quotient, map_sub, sub_eq_zero]
  obtain ⟨z,hz⟩ := hs a i b hx j P hp
  have e := (faultMatrix_actual C L W Z b P).trans hz
  have ev (x y : Fin K × Fin 1) := congrFun (congrFun e x) y
  by_cases hrt : r = t
  · subst t
    simp only [if_pos rfl]
    exact (ev r r).trans ((by simp : (z • (1 : Operator (Fin K × Fin 1))) r r =
      (z • (1 : Operator (Fin K × Fin 1))) k k).trans (ev k k).symm)
  · simpa [Matrix.map_apply, Matrix.one_apply, hrt] using ev r t

theorem safe_field_scalar (k : Fin K × Fin 1)
    (hv : faultIdeal C (layoutSupport L) k ≤ RingHom.ker ψ)
    (a : List (Fin h)) (i : Fin h) (b : List (Fin h)) (hx : List.finRange h = a ++ i :: b)
    (j : Fin n) (P : Operator (QubitBasis n)) (hp : SupportedOn P ((L i).support j)) :
    ∃ z : F, C.encoding.conjTranspose.map (algebraMap ℂ F) *
       (fieldLayerSequenceEval (b.map (solutionFieldLayer C L ψ)) *
        P.map (algebraMap ℂ F) * fieldLayerSequenceInv (b.map (solutionFieldLayer C L ψ))) *
          C.encoding.map (algebraMap ℂ F) = z • (1 : Matrix (Fin K × Fin 1) (Fin K × Fin 1) F) := by
  rw [← faultMatrix_map]
  refine ⟨circuitPointMap C (layoutSupport L) ψ (faultMatrix C (layoutSupport L) b P k k), ?_⟩
  ext r t
  have e : circuitPointMap C (layoutSupport L) ψ (faultMatrix C (layoutSupport L) b P r t -
      if r = t then faultMatrix C (layoutSupport L) b P k k else 0) = 0 :=
    hv (Ideal.subset_span ⟨a, i, b, hx, j, P, hp, r, t, rfl⟩)
  rw [map_sub, sub_eq_zero] at e
  by_cases he : r = t <;> simpa [Matrix.one_apply, he] using e

end CriticalDepth.Manuscript
