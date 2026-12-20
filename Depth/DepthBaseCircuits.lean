module

public import Depth.DepthBaseAlgebra

@[expose] public section

set_option maxHeartbeats 3000000

/- AlgebraicFiniteImage -/
section Merged_AlgebraicFiniteImage
/-!
# A derivational criterion for finite algebraic evaluation images

This module combines the scalar-constants criterion, the minimal-prime
integrality argument, and finiteness of evaluations of integral
coordinates. Its derivative-vanishing premise is a substantive hypothesis
to be established from the actual circuit and code equations.
-/

namespace CriticalDepth

universe u v w

variable (F : Type u) (R : Type v)
variable [Field F] [CommRing R] [Algebra F R]

/-- The canonical algebra homomorphism into the fraction ring of an ideal
quotient. A prime ideal will later make the codomain a field. -/
noncomputable def quotientFractionMap (p : Ideal R) :
    R →ₐ[F] FractionRing (R ⧸ p) :=
  (IsScalarTower.toAlgHom F (R ⧸ p) (FractionRing (R ⧸ p))).comp
    (Ideal.Quotient.mkₐ F p)

/-- For a prime ideal, passing from its quotient domain to its fraction
field introduces no further kernel. -/
theorem quotientFractionMap_ker (p : Ideal R) [p.IsPrime] :
    RingHom.ker (quotientFractionMap F R p).toRingHom = p := by
  ext r
  change algebraMap (R ⧸ p) (FractionRing (R ⧸ p))
      (Ideal.Quotient.mk p r) = 0 ↔ r ∈ p
  constructor
  · intro hr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p))
    simpa only [map_zero] using hr
  · intro hr
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

section PrimeDerivationCriterion

variable [IsAlgClosed F] [CharZero F] [IsNoetherianRing R]

/-- Vanishing of all base-linear derivatives in the minimal-prime fraction
fields forces an element of a Noetherian algebra to be integral. -/
theorem isIntegral_of_minimalPrime_derivations
    (r : R)
    (h : ∀ p ∈ (⊥ : Ideal R).minimalPrimes,
      ∀ d : Derivation F (FractionRing (R ⧸ p)) (FractionRing (R ⧸ p)),
        d (quotientFractionMap F R p r) = 0) :
    IsIntegral F r := by
  apply isIntegral_of_scalar_mod_minimalPrimes F R r
  intro p hp
  letI : p.IsPrime := hp.isPrime
  let K := FractionRing (R ⧸ p)
  letI : CharZero K := ⟨by
    intro m n hmn
    have hF : (m : F) = (n : F) :=
      (algebraMap F K).injective (by simpa only [map_natCast] using hmn)
    exact Nat.cast_injective hF⟩
  obtain ⟨c, hc⟩ :=
    exists_scalar_mod_kernel_of_forall_derivation_eq_zero F K R
      (quotientFractionMap F R p) r (h p hp)
  refine ⟨c, ?_⟩
  change r - algebraMap F R c ∈
    RingHom.ker (quotientFractionMap F R p).toRingHom at hc
  rw [quotientFractionMap_ker F R p] at hc
  exact hc

/-- A finite collection of coordinates has a finite evaluation image if
all their relative derivatives vanish in every minimal-prime fraction
field. This statement includes nonreduced coordinate algebras. -/
theorem evaluation_image_finite_of_minimalPrime_derivations
    {ι : Type w} [Fintype ι] (r : ι → R)
    (h : ∀ i, ∀ p ∈ (⊥ : Ideal R).minimalPrimes,
      ∀ d : Derivation F (FractionRing (R ⧸ p)) (FractionRing (R ⧸ p)),
        d (quotientFractionMap F R p (r i)) = 0) :
    (Set.range fun f : R →ₐ[F] F => fun i => f (r i)).Finite := by
  apply integral_coordinate_evaluation_image_finite r
  intro i
  exact isIntegral_of_minimalPrime_derivations F R (r i) (h i)

/-- A field-valued formulation of the criterion. This lets an application
prove its derivative identity for arbitrary field-valued solutions of the
coordinate equations and then specialize to the prime fraction fields. -/
theorem evaluation_image_finite_of_all_field_derivations
    {ι : Type w} [Fintype ι] (r : ι → R)
    (h : ∀ (K : Type v) [Field K] [Algebra F K]
      (φ : R →ₐ[F] K) (i : ι) (d : Derivation F K K),
        d (φ (r i)) = 0) :
    (Set.range fun f : R →ₐ[F] F => fun i => f (r i)).Finite := by
  apply evaluation_image_finite_of_minimalPrime_derivations F R r
  intro i p hp d
  letI : p.IsPrime := hp.isPrime
  exact h (FractionRing (R ⧸ p)) (quotientFractionMap F R p) i d

end PrimeDerivationCriterion

end CriticalDepth
end Merged_AlgebraicFiniteImage

/- CircuitParameters -/
section Merged_CircuitParameters
/-!
# A polynomial presentation containing every circuit on one support arrangement

Forward gates and inverse gates have independent local matrix variables.
Logical and gauge factors also have independent inverse variables. The
relations impose two-sided inverses and both encoded intertwining equations.
These are definitions of the proposed algebraic presentation. The actual
unitary-evaluation correspondence and its derivation-vanishing theorem are
separate open proof obligations, not assumptions of a claimed main proof.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped BigOperators Kronecker

abbrev GateIndex (n h : ℕ) := Fin h × Fin n

abbrev CircuitVariable {n : ℕ} (dim : Fin n → ℕ) (K g h : ℕ)
    (support : GateIndex n h → Finset (Fin n)) :=
  (Σ p : GateIndex n h,
    Bool × LocalBasis dim (support p) × LocalBasis dim (support p)) ⊕
  (Bool × Fin K × Fin K) ⊕ (Bool × Fin g × Fin g)

/-- Coefficient-wise extension of an actual local complex-matrix basis. -/
def coefficientEmbed {n : ℕ} {dim : Fin n → ℕ} {R : Type*}
    [CommRing R] [Algebra ℂ R] (S : Finset (Fin n))
    (A : Matrix (LocalBasis dim S) (LocalBasis dim S) R) :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) R :=
  ∑ a, ∑ b, A a b •
    (localEmbed S (Matrix.single a b (1 : ℂ))).map (algebraMap ℂ R)

section Presentation

variable {n K g h : ℕ} {dim : Fin n → ℕ}
variable (support : GateIndex n h → Finset (Fin n))

abbrev CircuitPolynomial := MvPolynomial (CircuitVariable dim K g h support) ℂ

def localGatePolynomial (p : GateIndex n h) (inverse : Bool) :
    Matrix (LocalBasis dim (support p)) (LocalBasis dim (support p))
      (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  fun a b => MvPolynomial.X (.inl ⟨p, inverse, a, b⟩)

def physicalGatePolynomial (p : GateIndex n h) (inverse : Bool) :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  coefficientEmbed (support p) (localGatePolynomial support p inverse)

def logicalPolynomial (inverse : Bool) :
    Matrix (Fin K) (Fin K) (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  fun a b => MvPolynomial.X (.inr (.inl (inverse, a, b)))

def gaugePolynomial (inverse : Bool) :
    Matrix (Fin g) (Fin g) (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  fun a b => MvPolynomial.X (.inr (.inr (inverse, a, b)))

def executionGateIndices : List (GateIndex n h) :=
  (List.ofFn fun layer : Fin h => List.ofFn fun slot : Fin n => (layer, slot)).flatten

def totalPolynomial :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  ((executionGateIndices (n := n) (h := h)).map
    (fun p => physicalGatePolynomial support p false)).reverse.prod

def inverseTotalPolynomial :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  ((executionGateIndices (n := n) (h := h)).map
    (fun p => physicalGatePolynomial support p true)).prod

def matrixRelationEntries {ι κ : Type*}
    (A B : Matrix ι κ (CircuitPolynomial (dim := dim) (K := K) (g := g) support)) : Set (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  Set.range fun p : ι × κ => A p.1 p.2 - B p.1 p.2

def inverseRelationEntries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι (CircuitPolynomial (dim := dim) (K := K) (g := g) support)) : Set (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  matrixRelationEntries support (A * B) 1 ∪
    matrixRelationEntries support (B * A) 1

def circuitRelations (C : Code n dim K g) : Set (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  (⋃ p : GateIndex n h,
    inverseRelationEntries support (physicalGatePolynomial support p false)
      (physicalGatePolynomial support p true)) ∪
  inverseRelationEntries support (logicalPolynomial support false) (logicalPolynomial support true) ∪
  inverseRelationEntries support (gaugePolynomial support false) (gaugePolynomial support true) ∪
  matrixRelationEntries support
    (totalPolynomial support * C.encoding.map MvPolynomial.C)
    (C.encoding.map MvPolynomial.C *
      (logicalPolynomial support false ⊗ₖ gaugePolynomial support false)) ∪
  matrixRelationEntries support
    (C.encoding.conjTranspose.map MvPolynomial.C * totalPolynomial support)
    ((logicalPolynomial support false ⊗ₖ gaugePolynomial support false) *
      C.encoding.conjTranspose.map MvPolynomial.C)

def circuitIdeal (C : Code n dim K g) : Ideal (CircuitPolynomial (dim := dim) (K := K) (g := g) support) :=
  Ideal.span (circuitRelations support C)

abbrev CircuitCoordinateRing (C : Code n dim K g) :=
  CircuitPolynomial (dim := dim) (K := K) (g := g) support ⧸ circuitIdeal support C

end Presentation

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_CircuitParameters

/- LayerOperations -/
section Merged_LayerOperations
/-!
# Operations on actual full-register layers

Layer inversion reverses the gate slots before taking adjoints. It therefore
does not assume an unproved permutation law for the layer product. The
single-gate constructor keeps the same physical register and uses identity
gates on empty supports in every other slot.
-/

noncomputable section

namespace CriticalDepth

open Matrix

theorem isUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsUnitary (1 : Operator ι) := by
  constructor <;> simp

theorem isUnitary_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Operator ι} (hU : IsUnitary U) : IsUnitary (star U) := by
  constructor
  · simpa only [star_star] using hU.2
  · simpa only [star_star] using hU.1

theorem isUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Operator ι} (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U * V) := by
  constructor
  · calc
      star (U * V) * (U * V) = star V * (star U * U) * V := by
        simp only [star_mul, mul_assoc]
      _ = 1 := by rw [hU.1, mul_one, hV.1]
  · calc
      (U * V) * star (U * V) = U * (V * star V) * star U := by
        simp only [star_mul, mul_assoc]
      _ = 1 := by rw [hV.2, mul_one, hU.2]

theorem matrixList_prod_isUnitary
    {ι : Type*} [Fintype ι] [DecidableEq ι] (gates : List (Operator ι))
    (hgate : ∀ U ∈ gates, IsUnitary U) : IsUnitary gates.prod := by
  revert hgate
  induction gates with
  | nil =>
      intro hgate
      exact isUnitary_one
  | cons U gates ih =>
      intro hgate
      have hU := hgate U (by simp)
      have hg : ∀ V ∈ gates, IsUnitary V := by
        intro V hV
        exact hgate V (by simp [hV])
      exact isUnitary_mul hU (ih hg)

theorem star_matrixList_prod
    {ι : Type*} [Fintype ι] [DecidableEq ι] (gates : List (Operator ι)) :
    star gates.prod = (gates.reverse.map star).prod := by
  induction gates with
  | nil => simp
  | cons U gates ih =>
      simp [List.prod_cons, star_mul, ih, List.reverse_cons, List.map_append, List.prod_append]

private theorem reverse_ofFn_slots {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp [Fin.rev] <;> omega

namespace Manuscript

variable {n q : ℕ} {dim : Fin n → ℕ}

def Layer.adjoint (L : Layer n dim q) : Layer n dim q where
  support i := L.support i.rev
  gate i := star (L.gate i.rev)
  disjoint := by
    intro i j hij
    apply L.disjoint
    intro h
    apply hij
    have hh := congrArg Fin.rev h
    simpa only [Fin.rev_rev] using hh
  arity i := L.arity i.rev
  locality i := by
    change SupportedOn (L.gate i.rev).conjTranspose (L.support i.rev)
    exact (L.locality i.rev).conjTranspose
  unitary i := isUnitary_star (L.unitary i.rev)

theorem Layer.evalIsUnitary (L : Layer n dim q) : IsUnitary L.eval := by
  apply matrixList_prod_isUnitary
  intro U hU
  have hU' : ∃ i, L.gate i = U := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hU
  obtain ⟨i, rfl⟩ := hU'
  exact L.unitary i

theorem Layer.eval_adjoint (L : Layer n dim q) : L.adjoint.eval = star L.eval := by
  simp [Layer.eval, Layer.adjoint, reverse_ofFn_slots, List.map_ofFn,
    star_matrixList_prod, Fin.rev_rev, Function.comp_def]

theorem layerSequenceEval_isUnitary (layers : List (Layer n dim q)) :
    IsUnitary (layerSequenceEval layers) := by
  induction layers with
  | nil => exact isUnitary_one
  | cons L layers ih =>
      exact isUnitary_mul ih L.evalIsUnitary

theorem layerSequenceEval_append (first second : List (Layer n dim q)) :
    layerSequenceEval (first ++ second) =
      layerSequenceEval second * layerSequenceEval first := by
  induction first with
  | nil => simp [layerSequenceEval]
  | cons L first ih => simp [layerSequenceEval, ih, mul_assoc]

theorem layerSequenceEval_reverse_adjoint (layers : List (Layer n dim q)) :
    layerSequenceEval (layers.reverse.map Layer.adjoint) = star (layerSequenceEval layers) := by
  induction layers with
  | nil => simp [layerSequenceEval]
  | cons L layers ih =>
      have ih' : layerSequenceEval (layers.map Layer.adjoint).reverse =
          star (layerSequenceEval layers) := by
        simpa only [List.map_reverse] using ih
      simp [List.reverse_cons, List.map_append, layerSequenceEval_append,
        layerSequenceEval, Layer.eval_adjoint, ih', star_mul]

def singleGateLayer (hn : 0 < n) (S : Finset (Fin n))
    (U : Operator (PhysicalBasis n dim)) (hS : S.card ≤ q)
    (hsupported : SupportedOn U S) (hunitary : IsUnitary U) : Layer n dim q where
  support i := if i.val = 0 then S else ∅
  gate i := if i.val = 0 then U else 1
  disjoint := by
    intro i j hij
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact False.elim (hij (Fin.ext (hi.trans hj.symm)))
      · simp [hi, hj]
    · simp [hi]
  arity i := by
    by_cases hi : i.val = 0
    · simpa [hi] using hS
    · simp [hi]
  locality i := by
    by_cases hi : i.val = 0
    · simpa [hi] using hsupported
    · simpa [hi] using supportedOn_one (dim := dim) (∅ : Finset (Fin n))
  unitary i := by
    by_cases hi : i.val = 0
    · simpa [hi] using hunitary
    · simpa [hi] using (isUnitary_one (ι := PhysicalBasis n dim))

theorem singleGateLayer_eval (hn : 0 < n) (S : Finset (Fin n))
    (U : Operator (PhysicalBasis n dim)) (hS : S.card ≤ q)
    (hsupported : SupportedOn U S) (hunitary : IsUnitary U) :
    (singleGateLayer hn S U hS hsupported hunitary).eval = U := by
  cases n with
  | zero => omega
  | succ m =>
      simp [Layer.eval, singleGateLayer, List.ofFn_succ, List.reverse_cons, List.prod_append]

end Manuscript
end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_LayerOperations

/- PauliSpan -/
section Merged_PauliSpan
/-!
# Pauli strings span every finite-qubit operator space

This is an explicit matrix expansion over complex scalars. It uses all
operators, including non-Hermitian operators, and all physical basis entries.
The code-distance argument can therefore apply it to an arbitrary supported
undetectable operator without adding a Pauli-witness hypothesis.
-/

noncomputable section

namespace CriticalDepth

open Matrix
open scoped BigOperators

theorem matrix_eq_sum_matrixUnits
    {α : Type*} [Fintype α] [DecidableEq α] (A : Operator α) :
    A = ∑ i : α, ∑ j : α, A i j • matrixUnit i j := by
  classical
  funext x y
  simp only [Matrix.sum_apply]
  change A x y = ∑ i : α, ∑ j : α, A i j * (if x = i ∧ y = j then 1 else 0)
  simp [ite_and, mul_ite]

theorem tensorEntries_sum
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {α β : I → Type*}
    (A : ∀ i, J → Matrix (α i) (β i) ℂ) :
    tensorEntries (fun i => ∑ j : J, A i j) =
      ∑ p : I → J, tensorEntries (fun i => A i (p i)) := by
  classical
  ext x y
  simp only [tensorEntries, Matrix.sum_apply]
  exact Fintype.prod_sum (fun i j => A i j (x i) (y i))

namespace Manuscript

def singlePauliCoefficient (A : Operator (Fin 2)) : SinglePauli → ℂ
  | .I => (A 0 0 + A 1 1) / 2
  | .X => (A 0 1 + A 1 0) / 2
  | .Y => Complex.I * (A 0 1 - A 1 0) / 2
  | .Z => (A 0 0 - A 1 1) / 2

theorem singlePauli_expansion (A : Operator (Fin 2)) :
    A = ∑ p : SinglePauli, singlePauliCoefficient A p • p.matrix := by
  classical
  have hu : (Finset.univ : Finset SinglePauli) = {.I, .X, .Y, .Z} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hu, singlePauliCoefficient, SinglePauli.matrix] <;>
    ring_nf <;> simp only [pow_two, Complex.I_mul_I] <;> ring

def tensorPauli {I : Type*} [Fintype I] (p : I → SinglePauli) :
    Operator (I → Fin 2) :=
  tensorEntries (fun i => (p i).matrix)

def pauliTensorSpan (I : Type*) [Fintype I] : Submodule ℂ (Operator (I → Fin 2)) :=
  Submodule.span ℂ (Set.range (tensorPauli (I := I)))

theorem matrixUnit_eq_tensorEntries
    {I : Type*} [Fintype I] [DecidableEq I] (x y : I → Fin 2) :
    matrixUnit x y = tensorEntries (fun i => matrixUnit (x i) (y i)) := by
  classical
  ext a b
  by_cases h : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h
    simp [matrixUnit, tensorEntries]
  · have hex : ∃ i, a i ≠ x i ∨ b i ≠ y i := by
      by_contra hn
      apply h
      constructor
      · funext i
        by_contra hi
        exact hn ⟨i, Or.inl hi⟩
      · funext i
        by_contra hi
        exact hn ⟨i, Or.inr hi⟩
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j, matrixUnit (x j) (y j) (a j) (b j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rcases hi with hi | hi <;> simp [matrixUnit, hi]
    simpa [tensorEntries, matrixUnit, h] using hzero.symm

theorem matrixUnit_mem_pauliTensorSpan
    {I : Type*} [Fintype I] [DecidableEq I] (x y : I → Fin 2) :
    matrixUnit x y ∈ pauliTensorSpan I := by
  classical
  rw [matrixUnit_eq_tensorEntries]
  have hlocal : (fun i => matrixUnit (x i) (y i)) =
      (fun i => ∑ p : SinglePauli,
        singlePauliCoefficient (matrixUnit (x i) (y i)) p • p.matrix) := by
    funext i
    exact singlePauli_expansion (matrixUnit (x i) (y i))
  rw [hlocal, tensorEntries_sum]
  apply Submodule.sum_mem
  intro p hp
  rw [tensorEntries_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨p, rfl⟩

theorem tensorPauli_span_eq_top
    {I : Type*} [Fintype I] [DecidableEq I] : pauliTensorSpan I = ⊤ := by
  classical
  apply top_unique
  intro A hA
  rw [matrix_eq_sum_matrixUnits A]
  apply Submodule.sum_mem
  intro x hx
  apply Submodule.sum_mem
  intro y hy
  exact Submodule.smul_mem _ _ (matrixUnit_mem_pauliTensorSpan x y)

theorem unphased_pauliMatrix_span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (fun p : Fin n → SinglePauli => pauliMatrix (0 : Fin 4) p)) =
      (⊤ : Submodule ℂ (Operator (QubitBasis n))) := by
  simp_rw [pauliMatrix_zero_eq_tensorEntries]
  change pauliTensorSpan (Fin n) = ⊤
  exact tensorPauli_span_eq_top

theorem local_pauliTensor_span_eq_top {n : ℕ} (S : Finset (Fin n)) :
    Submodule.span ℂ (Set.range (fun p : S → SinglePauli => tensorEntries (fun i => (p i).matrix))) =
      (⊤ : Submodule ℂ (Operator (LocalBasis (fun _ : Fin n => 2) S))) := by
  change pauliTensorSpan S = ⊤
  exact tensorPauli_span_eq_top

theorem pauliMatrix_eq_localEmbed_of_outside_identity
    {n : ℕ} (S : Finset (Fin n)) (p : Fin n → SinglePauli)
    (hout : ∀ i, i ∉ S → p i = .I) :
    pauliMatrix (0 : Fin 4) p =
      localEmbed S (tensorPauli (fun i : S => p i.1)) := by
  classical
  ext x y
  let f : Fin n → ℂ := fun i => (p i).matrix (x i) (y i)
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · have hprod : (∏ i ∈ S, f i) = ∏ i, f i := by
      apply Finset.prod_subset (Finset.subset_univ S)
      intro i hi hiS
      dsimp [f]
      rw [hout i hiS]
      change (1 : Operator (Fin 2)) (x i) (y i) = 1
      rw [hxy i hiS]
      simp [Matrix.one_apply]
    have hlocal : (∏ i : S, f i.1) = ∏ i ∈ S, f i := Finset.prod_coe_sort S f
    change (Complex.I ^ 0) * (∏ i, f i) =
      if ∀ i, i ∉ S → x i = y i then ∏ i : S, f i.1 else 0
    rw [if_pos hxy, pow_zero, one_mul]
    exact hprod.symm.trans hlocal.symm
  · have hex : ∃ i, i ∉ S ∧ x i ≠ y i := by
      by_contra hn
      apply hxy
      intro i hiS
      by_contra hi
      exact hn ⟨i, hiS, hi⟩
    obtain ⟨i, hiS, hi⟩ := hex
    have hzero : (∏ j, f j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      dsimp [f]
      rw [hout i hiS]
      simp [SinglePauli.matrix, Matrix.one_apply, hi]
    change (Complex.I ^ 0) * (∏ j, f j) =
      if ∀ i, i ∉ S → x i = y i then ∏ i : S, f i.1 else 0
    rw [if_neg hxy, pow_zero, one_mul]
    exact hzero

theorem pauliMatrix_supportedOn_of_outside_identity
    {n : ℕ} (S : Finset (Fin n)) (p : Fin n → SinglePauli)
    (hout : ∀ i, i ∉ S → p i = .I) :
    SupportedOn (pauliMatrix (0 : Fin 4) p) S := by
  exact ⟨tensorPauli (fun i : S => p i.1),
    pauliMatrix_eq_localEmbed_of_outside_identity S p hout⟩

def extendLocalPauli {n : ℕ} (S : Finset (Fin n)) (p : S → SinglePauli) :
    Fin n → SinglePauli :=
  fun i => if hi : i ∈ S then p ⟨i, hi⟩ else .I

theorem pauliMatrix_extendLocalPauli_eq_localEmbed
    {n : ℕ} (S : Finset (Fin n)) (p : S → SinglePauli) :
    pauliMatrix (0 : Fin 4) (extendLocalPauli S p) = localEmbed S (tensorPauli p) := by
  classical
  have hout : ∀ i, i ∉ S → extendLocalPauli S p i = .I := by
    intro i hi
    simp [extendLocalPauli, hi]
  have hrestrict : (fun i : S => extendLocalPauli S p i.1) = p := by
    funext i
    simp [extendLocalPauli, i.2]
  have h := pauliMatrix_eq_localEmbed_of_outside_identity S (extendLocalPauli S p) hout
  simpa only [hrestrict] using h

theorem pauliMatrix_extendLocalPauli_supportedOn
    {n : ℕ} (S : Finset (Fin n)) (p : S → SinglePauli) :
    SupportedOn (pauliMatrix (0 : Fin 4) (extendLocalPauli S p)) S := by
  exact ⟨tensorPauli p, pauliMatrix_extendLocalPauli_eq_localEmbed S p⟩

end Manuscript
end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_PauliSpan

/- ScalarExtension -/
section Merged_ScalarExtension
/-!
# Scalar extension of concrete tensor support and distance detection

The supported submodule is generated by actual complex supported matrices.
No support or distance law over the extension field is assumed as an axiom.
Relative derivations may differentiate extension-field coefficients while
annihilating the complex matrix generators.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem constantMatrix_zero {ι κ : Type*} :
    (0 : Matrix ι κ ℂ).map (algebraMap ℂ K) = 0 := by
  ext i j
  exact map_zero (algebraMap ℂ K)

theorem constantMatrix_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (algebraMap ℂ K) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]

theorem constantMatrix_add {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    (A + B).map (algebraMap ℂ K) =
      A.map (algebraMap ℂ K) + B.map (algebraMap ℂ K) := by
  ext i j
  exact map_add (algebraMap ℂ K) (A i j) (B i j)

theorem constantMatrix_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    (A * B).map (algebraMap ℂ K) =
      A.map (algebraMap ℂ K) * B.map (algebraMap ℂ K) := by
  ext i j
  change algebraMap ℂ K (∑ k, A i k * B k j) =
    ∑ k, algebraMap ℂ K (A i k) * algebraMap ℂ K (B k j)
  simp only [map_sum, map_mul]

theorem constantMatrix_kronecker {ι κ μ ν : Type*}
    (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) :
    (A ⊗ₖ B).map (algebraMap ℂ K) =
      A.map (algebraMap ℂ K) ⊗ₖ B.map (algebraMap ℂ K) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact map_mul (algebraMap ℂ K) (A i j) (B a b)

/-- Entrywise extension of scalar constants, as an actual matrix ring map. -/
def constantMatrixHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →+* Matrix ι ι K where
  toFun := fun A => A.map (algebraMap ℂ K)
  map_one' := constantMatrix_one
  map_mul' := constantMatrix_mul
  map_zero' := constantMatrix_zero
  map_add' := constantMatrix_add

@[simp] theorem constantMatrixHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    constantMatrixHom (K := K) ι A = A.map (algebraMap ℂ K) := rfl

variable {n : ℕ} {dim : Fin n → ℕ}

/-- The extension-field span of mapped, genuinely tensor-local complex matrices. -/
def supportedSpan (S : Finset (Fin n)) :
    Submodule K (Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K) :=
  Submodule.span K
    ((constantMatrixHom (K := K) (PhysicalBasis n dim)) ''
      {O : Operator (PhysicalBasis n dim) | SupportedOn O S})

theorem constant_mem_supportedSpan {S : Finset (Fin n)}
    {O : Operator (PhysicalBasis n dim)} (hO : SupportedOn O S) :
    O.map (algebraMap ℂ K) ∈ supportedSpan (K := K) S := by
  apply Submodule.subset_span
  exact ⟨O, hO, rfl⟩

theorem supportedSpan_mono {S T : Finset (Fin n)} (hST : S ⊆ T) :
    supportedSpan (K := K) (dim := dim) S ≤ supportedSpan (K := K) T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨O, hO, rfl⟩
  exact constant_mem_supportedSpan (hO.mono hST)

theorem matrixDerivation_smul {ι κ : Type*} (D : Derivation ℂ K K)
    (z : K) (A : Matrix ι κ K) :
    matrixDerivation D (z • A) =
      D z • A + z • matrixDerivation D A := by
  ext i j
  simp [matrixDerivation, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

theorem one_mem_supportedSpan (S : Finset (Fin n)) :
    (1 : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K) ∈
      supportedSpan (K := K) S := by
  simpa only [constantMatrix_one] using
    (constant_mem_supportedSpan (K := K) (supportedOn_one (dim := dim) S))

/-- Product support is inherited from the actual complex tensor generators. -/
theorem supportedSpan_mul {S T : Finset (Fin n)}
    {A B : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hA : A ∈ supportedSpan (K := K) S) (hB : B ∈ supportedSpan (K := K) T) :
    A * B ∈ supportedSpan (K := K) (S ∪ T) := by
  induction hA using Submodule.span_induction with
  | mem X hX =>
      obtain ⟨O, hO, rfl⟩ := hX
      induction hB using Submodule.span_induction with
      | mem Y hY =>
          obtain ⟨P, hP, rfl⟩ := hY
          simpa only [constantMatrix_mul, constantMatrixHom_apply] using
            (constant_mem_supportedSpan (K := K) (hO.mul hP))
      | zero => simp
      | add X Y _hX _hY ihX ihY =>
          rw [mul_add]
          exact (supportedSpan (K := K) (S ∪ T)).add_mem ihX ihY
      | smul a X _hX ih =>
          rw [mul_smul_comm]
          exact (supportedSpan (K := K) (S ∪ T)).smul_mem a ih
  | zero => simp
  | add X Y _hX _hY ihX ihY =>
      rw [add_mul]
      exact (supportedSpan (K := K) (S ∪ T)).add_mem ihX ihY
  | smul a X _hX ih =>
      rw [smul_mul_assoc]
      exact (supportedSpan (K := K) (S ∪ T)).smul_mem a ih

/-- Disjoint-support commutation extends bilinearly from concrete complex matrices. -/
theorem supportedSpan_commute {S T : Finset (Fin n)}
    {A B : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hA : A ∈ supportedSpan (K := K) S) (hB : B ∈ supportedSpan (K := K) T)
    (hST : Disjoint S T) : Commute A B := by
  change A * B = B * A
  induction hA using Submodule.span_induction with
  | mem X hX =>
      obtain ⟨O, hO, rfl⟩ := hX
      induction hB using Submodule.span_induction with
      | mem Y hY =>
          obtain ⟨P, hP, rfl⟩ := hY
          have hc : O * P = P * O := hO.commute hP hST
          have hm := congrArg (constantMatrixHom (K := K) (PhysicalBasis n dim)) hc
          simpa only [map_mul] using hm
      | zero => simp
      | add X Y _hX _hY ihX ihY => rw [mul_add, add_mul, ihX, ihY]
      | smul a X _hX ih => rw [mul_smul_comm, smul_mul_assoc, ih]
  | zero => simp
  | add X Y _hX _hY ihX ihY => rw [add_mul, mul_add, ihX, ihY]
  | smul a X _hX ih => rw [smul_mul_assoc, mul_smul_comm, ih]

/-- Relative derivations preserve support because all complex generators are constant. -/
theorem matrixDerivation_mem_supportedSpan (D : Derivation ℂ K K)
    {S : Finset (Fin n)} {A : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hA : A ∈ supportedSpan (K := K) S) :
    matrixDerivation D A ∈ supportedSpan (K := K) S := by
  induction hA using Submodule.span_induction with
  | mem X hX =>
      obtain ⟨O, _hO, rfl⟩ := hX
      change matrixDerivation D (O.map (algebraMap ℂ K)) ∈ supportedSpan (K := K) S
      rw [matrixDerivation_constant]
      exact (supportedSpan (K := K) S).zero_mem
  | zero =>
      rw [matrixDerivation_zero]
      exact (supportedSpan (K := K) S).zero_mem
  | add X Y _hX _hY ihX ihY =>
      rw [matrixDerivation_add]
      exact (supportedSpan (K := K) S).add_mem ihX ihY
  | smul a X hX ih =>
      rw [matrixDerivation_smul]
      exact (supportedSpan (K := K) S).add_mem
        ((supportedSpan (K := K) S).smul_mem (D a) hX)
        ((supportedSpan (K := K) S).smul_mem a ih)

private theorem sandwich_add {ι α : Type*} [Fintype α]
    (E : Matrix ι α K) (V : Matrix α ι K) (A B : Matrix α α K) :
    E * (A + B) * V = E * A * V + E * B * V := by
  simp only [Matrix.mul_add, Matrix.add_mul]

private theorem sandwich_smul {ι α : Type*} [Fintype α]
    (E : Matrix ι α K) (V : Matrix α ι K) (z : K) (A : Matrix α α K) :
    E * (z • A) * V = z • (E * A * V) := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_eq_mul,
    mul_assoc, mul_left_comm, mul_comm]

/-- Gauge-only compression is a genuine extension-field linear subspace. -/
def gaugeOnlySubmodule {ℓ g : ℕ} (C : Code n dim ℓ g) :
    Submodule K (Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K) where
  carrier := {O | ∃ M : Matrix (Fin g) (Fin g) K,
    C.encoding.conjTranspose.map (algebraMap ℂ K) * O *
      C.encoding.map (algebraMap ℂ K) = (1 : Matrix (Fin ℓ) (Fin ℓ) K) ⊗ₖ M}
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    rintro A B ⟨MA, hA⟩ ⟨MB, hB⟩
    refine ⟨MA + MB, ?_⟩
    rw [sandwich_add, hA, hB, Matrix.kronecker_add]
  smul_mem' := by
    rintro z A ⟨M, hM⟩
    refine ⟨z • M, ?_⟩
    rw [sandwich_smul, hM, Matrix.kronecker_smul]

theorem constant_gaugeOnly {ℓ g : ℕ} (C : Code n dim ℓ g)
    {O : Operator (PhysicalBasis n dim)} (hO : GaugeOnly C O) :
    O.map (algebraMap ℂ K) ∈ gaugeOnlySubmodule (K := K) C := by
  obtain ⟨M, hM⟩ := hO
  refine ⟨M.map (algebraMap ℂ K), ?_⟩
  have hm := congrArg (fun A : Matrix (Fin ℓ × Fin g) (Fin ℓ × Fin g) ℂ =>
    A.map (algebraMap ℂ K)) hM
  rw [constantMatrix_mul, constantMatrix_mul, constantMatrix_kronecker,
    constantMatrix_one] at hm
  exact hm

/-- The original complex distance law implies its scalar extension by linear span. -/
theorem supportedSpan_le_gaugeOnlySubmodule {ℓ g d : ℕ} (C : Code n dim ℓ g)
    (hDetect : DetectsBelow C d) (S : Finset (Fin n)) (hS : S.card < d) :
    supportedSpan (K := K) S ≤ gaugeOnlySubmodule (K := K) C := by
  apply Submodule.span_le.mpr
  rintro _ ⟨O, hO, rfl⟩
  exact constant_gaugeOnly C (hDetect S hS O hO)

theorem detectsBelow_scalarExtension {ℓ g d : ℕ} (C : Code n dim ℓ g)
    (hDetect : DetectsBelow C d) (S : Finset (Fin n)) (hS : S.card < d)
    (O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K)
    (hO : O ∈ supportedSpan (K := K) S) :
    ∃ M : Matrix (Fin g) (Fin g) K,
      C.encoding.conjTranspose.map (algebraMap ℂ K) * O *
        C.encoding.map (algebraMap ℂ K) = (1 : Matrix (Fin ℓ) (Fin ℓ) K) ⊗ₖ M := by
  exact supportedSpan_le_gaugeOnlySubmodule C hDetect S hS hO

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_ScalarExtension

/- CircuitNormalization -/
section Merged_CircuitNormalization
/-!
# Arbitrary finite gate lists and the bounded slot model

The input layers have arbitrary finite lengths. Empty-support gates are
removed with their unit-modulus scalar recorded. The retained list keeps its
order and is padded with identity gates on empty supports. No physical site
or ancillary tensor factor is added, including when the register has no sites.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Classical Kronecker

variable {n q : ℕ} {dim : Fin n → ℕ}

structure ListGate (n : ℕ) (dim : Fin n → ℕ) (q : ℕ) where
  support : Finset (Fin n)
  gate : Operator (PhysicalBasis n dim)
  arity : support.card ≤ q
  locality : SupportedOn gate support
  unitary : IsUnitary gate

structure ArbitraryLayer (n : ℕ) (dim : Fin n → ℕ) (q : ℕ) where
  gates : List (ListGate n dim q)
  disjoint : gates.Pairwise (fun G H => Disjoint G.support H.support)

def identityListGate : ListGate n dim q where
  support := ∅
  gate := 1
  arity := by simp
  locality := supportedOn_one ∅
  unitary := isUnitary_one

def listGateEval (gates : List (ListGate n dim q)) : Operator (PhysicalBasis n dim) :=
  (gates.map ListGate.gate).reverse.prod

@[simp] theorem listGateEval_nil : listGateEval ([] : List (ListGate n dim q)) = 1 := by
  simp [listGateEval]

@[simp] theorem listGateEval_cons (G : ListGate n dim q) (gates : List (ListGate n dim q)) :
    listGateEval (G :: gates) = listGateEval gates * G.gate := by
  simp [listGateEval, List.reverse_cons, List.prod_append]

def ArbitraryLayer.eval (L : ArbitraryLayer n dim q) : Operator (PhysicalBasis n dim) :=
  listGateEval L.gates

/-- This recursive filter retains the original gate order. -/
def filterNonemptyGates : List (ListGate n dim q) → List (ListGate n dim q)
  | [] => []
  | G :: gates =>
      if G.support = ∅ then filterNonemptyGates gates
      else G :: filterNonemptyGates gates

theorem mem_filterNonemptyGates (G : ListGate n dim q) (gates : List (ListGate n dim q)) :
    G ∈ filterNonemptyGates gates ↔ G ∈ gates ∧ G.support ≠ ∅ := by
  induction gates with
  | nil => simp [filterNonemptyGates]
  | cons H gates ih =>
      by_cases hH : H.support = ∅
      · simp only [filterNonemptyGates, if_pos hH, ih, List.mem_cons]
        constructor
        · intro h
          exact ⟨Or.inr h.1, h.2⟩
        · rintro ⟨h | h, hne⟩
          · subst G
            exact False.elim (hne hH)
          · exact ⟨h, hne⟩
      · simp only [filterNonemptyGates, if_neg hH, List.mem_cons, ih]
        constructor
        · rintro (rfl | h)
          · exact ⟨Or.inl rfl, hH⟩
          · exact ⟨Or.inr h.1, h.2⟩
        · rintro ⟨h | h, hne⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, hne⟩

theorem filterNonemptyGates_pairwise (gates : List (ListGate n dim q))
    (h : gates.Pairwise (fun G H => Disjoint G.support H.support)) :
    (filterNonemptyGates gates).Pairwise (fun G H => Disjoint G.support H.support) := by
  revert h
  induction gates with
  | nil =>
      intro h
      simp [filterNonemptyGates]
  | cons G gates ih =>
      intro h
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
      by_cases hG : G.support = ∅
      · simpa only [filterNonemptyGates, if_pos hG] using ih htail
      · rw [filterNonemptyGates, if_neg hG, List.pairwise_cons]
        refine ⟨?_, ih htail⟩
        intro H hH
        exact hhead H ((mem_filterNonemptyGates H gates).mp hH).1

def listGateSupportUnion : List (ListGate n dim q) → Finset (Fin n)
  | [] => ∅
  | G :: gates => G.support ∪ listGateSupportUnion gates

theorem mem_listGateSupportUnion (x : Fin n) (gates : List (ListGate n dim q)) :
    x ∈ listGateSupportUnion gates ↔ ∃ G ∈ gates, x ∈ G.support := by
  induction gates with
  | nil => simp [listGateSupportUnion]
  | cons G gates ih =>
      simp only [listGateSupportUnion, Finset.mem_union, ih, List.mem_cons]
      aesop

theorem nonemptyGateList_length_le_union_card (gates : List (ListGate n dim q))
    (hpair : gates.Pairwise (fun G H => Disjoint G.support H.support))
    (hne : ∀ G ∈ gates, G.support ≠ ∅) :
    gates.length ≤ (listGateSupportUnion gates).card := by
  revert hpair hne
  induction gates with
  | nil =>
      intro hpair hne
      simp [listGateSupportUnion]
  | cons G gates ih =>
      intro hpair hne
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
      have hG : G.support ≠ ∅ := hne G (by simp)
      have htailne : ∀ H ∈ gates, H.support ≠ ∅ := by
        intro H hH
        exact hne H (by simp [hH])
      have hbound := ih htail htailne
      have hdis : Disjoint G.support (listGateSupportUnion gates) := by
        apply Finset.disjoint_left.mpr
        intro x hx hxu
        obtain ⟨H, hH, hxH⟩ := (mem_listGateSupportUnion x gates).mp hxu
        exact Finset.disjoint_left.mp (hhead H hH) hx hxH
      have hpos : 0 < G.support.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hG)
      simp only [List.length_cons, listGateSupportUnion, Finset.card_union_of_disjoint hdis]
      omega

theorem filterNonemptyGates_length_le (L : ArbitraryLayer n dim q) :
    (filterNonemptyGates L.gates).length ≤ n := by
  calc
    (filterNonemptyGates L.gates).length ≤
        (listGateSupportUnion (filterNonemptyGates L.gates)).card :=
      nonemptyGateList_length_le_union_card _ (filterNonemptyGates_pairwise _ L.disjoint)
        (fun G hG => ((mem_filterNonemptyGates G L.gates).mp hG).2)
    _ ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

theorem pairwise_append_identityGates (gates : List (ListGate n dim q))
    (hpair : gates.Pairwise (fun G H => Disjoint G.support H.support)) (k : ℕ) :
    (gates ++ List.replicate k (identityListGate : ListGate n dim q)).Pairwise
      (fun (G H : ListGate n dim q) => Disjoint G.support H.support) := by
  revert hpair
  induction gates with
  | nil =>
      intro hpair
      induction k with
      | zero => simp
      | succ k ih =>
          simp only [List.nil_append, List.replicate_succ, List.pairwise_cons] at *
          exact ⟨fun H _ => by simp [identityListGate], ih⟩
  | cons G gates ih =>
      intro hpair
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨?_, ih htail⟩
      intro H hH
      rcases List.mem_append.mp hH with hH | hH
      · exact hhead H hH
      · have heq : H = (identityListGate : ListGate n dim q) := by
          simp only [List.mem_replicate] at hH
          aesop
        subst H
        simp [identityListGate]

private theorem gateList_get_disjoint (gates : List (ListGate n dim q))
    (hpair : gates.Pairwise (fun G H => Disjoint G.support H.support))
    (i j : ℕ) (hi : i < gates.length) (hj : j < gates.length) (hij : i ≠ j) :
    Disjoint (gates[i]'hi).support (gates[j]'hj).support := by
  have hget := List.pairwise_iff_getElem.mp hpair
  by_cases hlt : i < j
  · exact hget i j hi hj hlt
  · have hgt : j < i := by omega
    exact (hget j i hj hi hgt).symm

def layerOfGateList (gates : List (ListGate n dim q)) (hlen : gates.length = n)
    (hpair : gates.Pairwise (fun G H => Disjoint G.support H.support)) : Layer n dim q where
  support i := (gates[i.val]'(by simpa only [hlen] using i.isLt)).support
  gate i := (gates[i.val]'(by simpa only [hlen] using i.isLt)).gate
  disjoint := by
    intro i j hij
    apply gateList_get_disjoint gates hpair i.val j.val
      (by simpa only [hlen] using i.isLt) (by simpa only [hlen] using j.isLt)
    intro heq
    apply hij
    exact Fin.ext heq
  arity i := (gates[i.val]'(by simpa only [hlen] using i.isLt)).arity
  locality i := (gates[i.val]'(by simpa only [hlen] using i.isLt)).locality
  unitary i := (gates[i.val]'(by simpa only [hlen] using i.isLt)).unitary

theorem layerOfGateList_eval (gates : List (ListGate n dim q)) (hlen : gates.length = n)
    (hpair : gates.Pairwise (fun G H => Disjoint G.support H.support)) :
    (layerOfGateList gates hlen hpair).eval = listGateEval gates := by
  have hlist : List.ofFn (layerOfGateList gates hlen hpair).gate = gates.map ListGate.gate := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, layerOfGateList]
  unfold Layer.eval listGateEval
  rw [hlist]

def ArbitraryLayer.normalized (L : ArbitraryLayer n dim q) : Layer n dim q :=
  layerOfGateList
    (filterNonemptyGates L.gates ++
      List.replicate (n - (filterNonemptyGates L.gates).length) identityListGate)
    (by
      simp only [List.length_append, List.length_replicate]
      have h := filterNonemptyGates_length_le L
      omega)
    (pairwise_append_identityGates _ (filterNonemptyGates_pairwise _ L.disjoint) _)

theorem ArbitraryLayer.normalized_eval (L : ArbitraryLayer n dim q) :
    L.normalized.eval = listGateEval (filterNonemptyGates L.gates) := by
  rw [ArbitraryLayer.normalized, layerOfGateList_eval]
  simp [listGateEval, List.map_append, List.reverse_append, List.prod_append, identityListGate]

theorem scalar_of_supportedOn_empty {U : Operator (PhysicalBasis n dim)}
    (hsupported : SupportedOn U ∅) : IsScalar U := by
  obtain ⟨A, rfl⟩ := hsupported
  have no_mem (j : Fin n) : j ∉ (∅ : Finset (Fin n)) := by simp
  let e : LocalBasis dim (∅ : Finset (Fin n)) :=
    fun i => False.elim (no_mem i.1 i.2)
  have hA : A = A e e • (1 : Operator (LocalBasis dim (∅ : Finset (Fin n)))) := by
    ext x y
    have hx : x = e := by
      funext i
      exact False.elim (no_mem i.1 i.2)
    have hy : y = e := by
      funext i
      exact False.elim (no_mem i.1 i.2)
    subst x
    subst y
    simp
  refine ⟨A e e, ?_⟩
  calc
    localEmbed ∅ A = localEmbed ∅ (A e e • (1 : Operator (LocalBasis dim ∅))) :=
      congrArg (localEmbed ∅) hA
    _ = A e e • (1 : Operator (PhysicalBasis n dim)) := by
      rw [localEmbed_smul, localEmbed_one]

private theorem normalization_phase_mul {a b : ℂ}
    (ha : star a * a = 1) (hb : star b * b = 1) : star (a * b) * (a * b) = 1 := by
  calc
    star (a * b) * (a * b) = (star a * a) * (star b * b) := by rw [star_mul]; ring
    _ = 1 := by rw [ha, hb, mul_one]

theorem listGateEval_filter_phase [Nonempty (PhysicalBasis n dim)]
    (gates : List (ListGate n dim q)) :
    ProjectivelyEquivalent (listGateEval gates) (listGateEval (filterNonemptyGates gates)) := by
  induction gates with
  | nil => exact projectivelyEquivalent_refl 1
  | cons G gates ih =>
      obtain ⟨z, hz, heval⟩ := ih
      by_cases hG : G.support = ∅
      · have hscalar : IsScalar G.gate := scalar_of_supportedOn_empty (by simpa [hG] using G.locality)
        obtain ⟨c, hc, hgate⟩ := projectivelyEquivalent_one_of_unitary_scalar G.unitary hscalar
        refine ⟨c * z, normalization_phase_mul hc hz, ?_⟩
        simp only [listGateEval_cons, filterNonemptyGates, if_pos hG, heval, hgate,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
      · refine ⟨z, hz, ?_⟩
        simp only [listGateEval_cons, filterNonemptyGates, if_neg hG, heval, smul_mul_assoc]

theorem ArbitraryLayer.normalization_phase [Nonempty (PhysicalBasis n dim)]
    (L : ArbitraryLayer n dim q) : ProjectivelyEquivalent L.eval L.normalized.eval := by
  rw [L.normalized_eval]
  exact listGateEval_filter_phase L.gates

theorem code_physicalBasis_nonempty {K g : ℕ} (C : Code n dim K g)
    (hK : 2 ≤ K) (hg : 1 ≤ g) : Nonempty (PhysicalBasis n dim) := by
  by_contra h
  letI : IsEmpty (PhysicalBasis n dim) := ⟨fun x => h ⟨x⟩⟩
  let j : Fin K × Fin g := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hdiag := congrArg (fun A : Operator (Fin K × Fin g) => A j j) C.isometry
  simp [Matrix.mul_apply] at hdiag

abbrev ArbitraryCircuit (n : ℕ) (dim : Fin n → ℕ) (q h : ℕ) :=
  Fin h → ArbitraryLayer n dim q

def arbitraryCircuitEval {h : ℕ} (c : ArbitraryCircuit n dim q h) :
    Operator (PhysicalBasis n dim) := (List.ofFn fun i => (c i).eval).reverse.prod

def ArbitraryCircuit.normalized {h : ℕ} (c : ArbitraryCircuit n dim q h) :
    Circuit n dim q h := fun i => (c i).normalized

private theorem normalization_projective_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' B B' : Operator ι}
    (hA : ProjectivelyEquivalent A A') (hB : ProjectivelyEquivalent B B') :
    ProjectivelyEquivalent (A * B) (A' * B') := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  refine ⟨b * a, normalization_phase_mul hb ha, ?_⟩
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem normalization_projective_prod
    {ι : Type*} [Fintype ι] [DecidableEq ι] (pairs : List (Operator ι × Operator ι))
    (h : ∀ p ∈ pairs, ProjectivelyEquivalent p.1 p.2) :
    ProjectivelyEquivalent (pairs.map Prod.fst).prod (pairs.map Prod.snd).prod := by
  revert h
  induction pairs with
  | nil =>
      intro h
      exact projectivelyEquivalent_refl 1
  | cons p pairs ih =>
      intro h
      have hp := h p (by simp)
      have htail : ∀ r ∈ pairs, ProjectivelyEquivalent r.1 r.2 := by
        intro r hr
        exact h r (by simp [hr])
      simpa only [List.map_cons, List.prod_cons] using normalization_projective_mul hp (ih htail)

theorem arbitraryCircuit_normalization_phase [Nonempty (PhysicalBasis n dim)]
    {h : ℕ} (c : ArbitraryCircuit n dim q h) :
    ProjectivelyEquivalent (arbitraryCircuitEval c) (circuitEval c.normalized) := by
  let pairs := (List.ofFn fun i => ((c i).eval, (c i).normalized.eval)).reverse
  have hp : ∀ p ∈ pairs, ProjectivelyEquivalent p.1 p.2 := by
    intro p hp
    have hp' : ∃ i, ((c i).eval, (c i).normalized.eval) = p := by
      simpa only [pairs, List.mem_reverse, List.mem_ofFn] using hp
    obtain ⟨i, rfl⟩ := hp'
    exact (c i).normalization_phase
  have hh := normalization_projective_prod pairs hp
  simpa [pairs, arbitraryCircuitEval, circuitEval, ArbitraryCircuit.normalized,
    List.map_reverse, List.map_ofFn, Function.comp_def] using hh

private theorem normalization_rect_smul_mul {α β γ : Type*} [Fintype β]
    (a : ℂ) (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (a • A) * B = a • (A * B) := by
  ext i j
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem normalization_rect_mul_smul {α β γ : Type*} [Fintype β]
    (a : ℂ) (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    A * (a • B) = a • (A * B) := by
  ext i j
  simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm, mul_assoc]

private theorem normalization_unitary_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ) {U : Operator ι}
    (ha : star a * a = 1) (hU : IsUnitary U) : IsUnitary (a • U) := by
  have ha' : a * star a = 1 := by simpa only [mul_comm] using ha
  constructor
  · simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hU.1]
    change (a * star a) • (1 : Operator ι) = 1
    rw [ha', one_smul]
  · simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hU.2]
    change (star a * a) • (1 : Operator ι) = 1
    rw [ha, one_smul]

theorem implements_of_projectivelyEquivalent_physical {K g : ℕ}
    (C : Code n dim K g) {U V : Operator (PhysicalBasis n dim)} {W : Operator (Fin K)}
    (hphase : ProjectivelyEquivalent U V) (himpl : Implements C U W) : Implements C V W := by
  obtain ⟨a, ha, hUV⟩ := hphase
  obtain ⟨hW, Z, hZ, hencoded⟩ := himpl
  have ha' : a * star a = 1 := by simpa only [mul_comm] using ha
  have hstar : star (star a) * star a = 1 := by simpa only [star_star] using ha'
  refine ⟨hW, star a • Z, normalization_unitary_smul _ hstar hZ, ?_⟩
  have hk : W ⊗ₖ (star a • Z) = star a • (W ⊗ₖ Z) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp [Matrix.kronecker_apply, smul_eq_mul, mul_left_comm]
  calc
    V * C.encoding = (star a * a) • (V * C.encoding) := by rw [ha, one_smul]
    _ = star a • (U * C.encoding) := by
      rw [hUV, normalization_rect_smul_mul, smul_smul]
    _ = star a • (C.encoding * (W ⊗ₖ Z)) := by rw [hencoded]
    _ = C.encoding * (W ⊗ₖ (star a • Z)) := by
      rw [hk, normalization_rect_mul_smul]

def arbitraryLogicalImage {K g : ℕ} (C : Code n dim K g) (q h : ℕ) :
    Set (ProjectiveOperator (Fin K)) :=
  {a | ∃ c : ArbitraryCircuit n dim q h, ∃ W : Operator (Fin K),
    Implements C (arbitraryCircuitEval c) W ∧ projectiveClass W = a}

theorem arbitraryLogicalImage_subset_logicalImage {K g h : ℕ}
    (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g) :
    arbitraryLogicalImage C q h ⊆ logicalImage C q h := by
  letI : Nonempty (PhysicalBasis n dim) := code_physicalBasis_nonempty C hK hg
  rintro a ⟨c, W, himpl, hclass⟩
  exact ⟨c.normalized, W,
    implements_of_projectivelyEquivalent_physical C (arbitraryCircuit_normalization_phase c) himpl,
    hclass⟩

def Layer.toArbitrary (L : Layer n dim q) : ArbitraryLayer n dim q where
  gates := List.ofFn fun i =>
    { support := L.support i, gate := L.gate i, arity := L.arity i,
      locality := L.locality i, unitary := L.unitary i }
  disjoint := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    apply L.disjoint ⟨i, hi⟩ ⟨j, hj⟩
    intro heq
    have hv : i = j := congrArg Fin.val heq
    omega

@[simp] theorem Layer.toArbitrary_eval (L : Layer n dim q) : L.toArbitrary.eval = L.eval := by
  simp [ArbitraryLayer.eval, Layer.toArbitrary, listGateEval, Layer.eval, List.map_ofFn,
    Function.comp_def]

theorem logicalImage_subset_arbitraryLogicalImage {K g h : ℕ} (C : Code n dim K g) :
    logicalImage C q h ⊆ arbitraryLogicalImage C q h := by
  rintro a ⟨c, W, himpl, hclass⟩
  refine ⟨fun i => (c i).toArbitrary, W, ?_, hclass⟩
  simpa only [arbitraryCircuitEval, circuitEval, Layer.toArbitrary_eval] using himpl

/-- The finite-list and bounded-slot models have exactly the same logical image. -/
theorem arbitraryLogicalImage_eq_logicalImage {K g h : ℕ}
    (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g) :
    arbitraryLogicalImage C q h = logicalImage C q h := by
  exact Set.Subset.antisymm (arbitraryLogicalImage_subset_logicalImage C hK hg)
    (logicalImage_subset_arbitraryLogicalImage C)

theorem arbitraryLogicalImage_finite_of_logicalImage_finite {K g h : ℕ}
    (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g)
    (hfinite : (logicalImage C q h).Finite) : (arbitraryLogicalImage C q h).Finite := by
  rw [arbitraryLogicalImage_eq_logicalImage C hK hg]
  exact hfinite

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_CircuitNormalization

/- FieldLightCone -/
section Merged_FieldLightCone
/-!
# Actual inverse-pair light cones over extension fields

The complex layer supplies only the finite site layout, disjointness, and arity.
The field-valued gates and inverse gates have concrete supported-span proofs.
There is no conjugation or Hermitian operation on the extension field.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix

variable {K : Type*} [Field K] [Algebra ℂ K]
variable {n q : ℕ} {dim : Fin n → ℕ}

theorem supportedSpan_mul_same {S : Finset (Fin n)}
    {A B : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hA : A ∈ supportedSpan (K := K) S) (hB : B ∈ supportedSpan (K := K) S) :
    A * B ∈ supportedSpan (K := K) S := by
  simpa only [Finset.union_self] using supportedSpan_mul hA hB

theorem supportedSpan_pair_conjugate_disjoint {S T : Finset (Fin n)}
    {O U Ui : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) S) (hU : U ∈ supportedSpan (K := K) T)
    (hST : Disjoint S T) (hUUi : U * Ui = 1) : U * O * Ui = O := by
  have hc : O * U = U * O := supportedSpan_commute hO hU hST
  rw [← hc, mul_assoc, hUUi, mul_one]

/-- Field-valued gates on a genuine disjoint complex support layout. -/
structure FieldLayer (n : ℕ) (dim : Fin n → ℕ) (q : ℕ) where
  layout : Layer n dim q
  gate : Fin n → GateWithInverse (PhysicalBasis n dim) K
  gate_locality : ∀ i, (gate i).1 ∈ supportedSpan (K := K) (layout.support i)
  inverse_locality : ∀ i, (gate i).2 ∈ supportedSpan (K := K) (layout.support i)
  inverse_identities : ∀ i, (gate i).1 * (gate i).2 = 1 ∧
    (gate i).2 * (gate i).1 = 1

def FieldLayer.eval (L : FieldLayer (K := K) n dim q) :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K :=
  gatePairProduct (List.ofFn L.gate).reverse

def FieldLayer.evalInv (L : FieldLayer (K := K) n dim q) :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K :=
  gatePairInverseProduct (List.ofFn L.gate).reverse

def FieldLayer.lightCone (L : FieldLayer (K := K) n dim q) (S : Finset (Fin n)) :
    Finset (Fin n) := L.layout.lightCone S

theorem FieldLayer.mutual_inverse (L : FieldLayer (K := K) n dim q) :
    L.eval * L.evalInv = 1 ∧ L.evalInv * L.eval = 1 := by
  apply gatePairProduct_mutual_inverse
  intro p hp
  have hp' : ∃ i, L.gate i = p := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hp
  obtain ⟨i, rfl⟩ := hp'
  exact L.inverse_identities i

theorem FieldLayer.logarithmic_gate_mem (L : FieldLayer (K := K) n dim q)
    (D : Derivation ℂ K K) (i : Fin n) :
    matrixDerivation D (L.gate i).1 * (L.gate i).2 ∈
      supportedSpan (K := K) (L.layout.support i) := by
  exact supportedSpan_mul_same
    (matrixDerivation_mem_supportedSpan D (L.gate_locality i)) (L.inverse_locality i)

theorem FieldLayer.backward_logarithmic_gate_mem (L : FieldLayer (K := K) n dim q)
    (D : Derivation ℂ K K) (i : Fin n) :
    (L.gate i).2 * matrixDerivation D (L.gate i).1 ∈
      supportedSpan (K := K) (L.layout.support i) := by
  exact supportedSpan_mul_same (L.inverse_locality i)
    (matrixDerivation_mem_supportedSpan D (L.gate_locality i))

private theorem supportedSpan_conjugate_pairProduct
    (gates : List (GateWithInverse (PhysicalBasis n dim) K)) (S : Finset (Fin n))
    (hstep : ∀ p ∈ gates, ∀ O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K,
      O ∈ supportedSpan (K := K) S → p.1 * O * p.2 ∈ supportedSpan (K := K) S) :
    ∀ O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K,
      O ∈ supportedSpan (K := K) S →
      gatePairProduct gates * O * gatePairInverseProduct gates ∈
        supportedSpan (K := K) S := by
  revert hstep
  induction gates with
  | nil =>
      intro hstep O hO
      simpa using hO
  | cons p gates ih =>
      intro hstep O hO
      have hg : ∀ r ∈ gates,
          ∀ P : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K,
          P ∈ supportedSpan (K := K) S →
          r.1 * P * r.2 ∈ supportedSpan (K := K) S := by
        intro r hr P hP
        exact hstep r (by simp [hr]) P hP
      have hinner := ih hg O hO
      have houter := hstep p (by simp) _ hinner
      simpa only [gatePairProduct_cons, gatePairInverseProduct_cons, mul_assoc]
        using houter

private theorem supportedSpan_inverse_conjugate_pairProduct
    (gates : List (GateWithInverse (PhysicalBasis n dim) K)) (S : Finset (Fin n))
    (hstep : ∀ p ∈ gates, ∀ O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K,
      O ∈ supportedSpan (K := K) S → p.2 * O * p.1 ∈ supportedSpan (K := K) S) :
    ∀ O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K,
      O ∈ supportedSpan (K := K) S →
      gatePairInverseProduct gates * O * gatePairProduct gates ∈
        supportedSpan (K := K) S := by
  revert hstep
  induction gates with
  | nil =>
      intro hstep O hO
      simpa using hO
  | cons p gates ih =>
      intro hstep O hO
      have hg : ∀ r ∈ gates,
          ∀ P : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K,
          P ∈ supportedSpan (K := K) S →
          r.2 * P * r.1 ∈ supportedSpan (K := K) S := by
        intro r hr P hP
        exact hstep r (by simp [hr]) P hP
      have hinner := hstep p (by simp) O hO
      have houter := ih hg _ hinner
      simpa only [gatePairProduct_cons, gatePairInverseProduct_cons, mul_assoc]
        using houter

/-- Forward conjugation has the same selective cone as the actual physical layout. -/
theorem FieldLayer.conjugate_mem_supportedSpan (L : FieldLayer (K := K) n dim q)
    (S : Finset (Fin n)) {O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) S) :
    L.eval * O * L.evalInv ∈ supportedSpan (K := K) (L.lightCone S) := by
  classical
  apply supportedSpan_conjugate_pairProduct (List.ofFn L.gate).reverse (L.lightCone S)
    ?_ O (supportedSpan_mono Finset.subset_union_left hO)
  intro p hp P hP
  have hp' : ∃ i, L.gate i = p := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hp
  obtain ⟨i, rfl⟩ := hp'
  rcases L.layout.support_subset_lightCone_or_disjoint S i with hsub | hdis
  · have hu := supportedSpan_mono hsub (L.gate_locality i)
    have hui := supportedSpan_mono hsub (L.inverse_locality i)
    exact supportedSpan_mul_same (supportedSpan_mul_same hu hP) hui
  · rw [supportedSpan_pair_conjugate_disjoint hP (L.gate_locality i)
      hdis.symm (L.inverse_identities i).1]
    exact hP

/-- Backward conjugation uses the actual inverse product, with no reordered premise. -/
theorem FieldLayer.inverse_conjugate_mem_supportedSpan
    (L : FieldLayer (K := K) n dim q) (S : Finset (Fin n))
    {O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) S) :
    L.evalInv * O * L.eval ∈ supportedSpan (K := K) (L.lightCone S) := by
  classical
  apply supportedSpan_inverse_conjugate_pairProduct (List.ofFn L.gate).reverse
    (L.lightCone S) ?_ O (supportedSpan_mono Finset.subset_union_left hO)
  intro p hp P hP
  have hp' : ∃ i, L.gate i = p := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hp
  obtain ⟨i, rfl⟩ := hp'
  rcases L.layout.support_subset_lightCone_or_disjoint S i with hsub | hdis
  · have hu := supportedSpan_mono hsub (L.gate_locality i)
    have hui := supportedSpan_mono hsub (L.inverse_locality i)
    exact supportedSpan_mul_same (supportedSpan_mul_same hui hP) hu
  · rw [supportedSpan_pair_conjugate_disjoint hP (L.inverse_locality i)
      hdis.symm (L.inverse_identities i).2]
    exact hP

theorem FieldLayer.lightCone_card_le (L : FieldLayer (K := K) n dim q)
    (S : Finset (Fin n)) (hq : 1 ≤ q) : (L.lightCone S).card ≤ q * S.card :=
  L.layout.lightCone_card_le S hq

def fieldLayerSequenceEval : List (FieldLayer (K := K) n dim q) →
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K
  | [] => 1
  | L :: layers => fieldLayerSequenceEval layers * L.eval

def fieldLayerSequenceInv : List (FieldLayer (K := K) n dim q) →
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K
  | [] => 1
  | L :: layers => L.evalInv * fieldLayerSequenceInv layers

def fieldLayerSequenceCone : List (FieldLayer (K := K) n dim q) →
    Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | L :: layers, S => fieldLayerSequenceCone layers (L.lightCone S)

def fieldLayerSequenceBackwardCone : List (FieldLayer (K := K) n dim q) →
    Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | L :: layers, S => L.lightCone (fieldLayerSequenceBackwardCone layers S)

theorem fieldLayerSequence_mutual_inverse (layers : List (FieldLayer (K := K) n dim q)) :
    fieldLayerSequenceEval layers * fieldLayerSequenceInv layers = 1 ∧
      fieldLayerSequenceInv layers * fieldLayerSequenceEval layers = 1 := by
  induction layers with
  | nil => simp [fieldLayerSequenceEval, fieldLayerSequenceInv]
  | cons L layers ih =>
      obtain ⟨hL, hLi⟩ := L.mutual_inverse
      obtain ⟨hR, hRi⟩ := ih
      constructor
      · calc
          fieldLayerSequenceEval (L :: layers) * fieldLayerSequenceInv (L :: layers) =
              fieldLayerSequenceEval layers * (L.eval * L.evalInv) *
                fieldLayerSequenceInv layers := by
            simp only [fieldLayerSequenceEval, fieldLayerSequenceInv, mul_assoc]
          _ = 1 := by rw [hL, mul_one, hR]
      · calc
          fieldLayerSequenceInv (L :: layers) * fieldLayerSequenceEval (L :: layers) =
              L.evalInv * (fieldLayerSequenceInv layers * fieldLayerSequenceEval layers) *
                L.eval := by
            simp only [fieldLayerSequenceEval, fieldLayerSequenceInv, mul_assoc]
          _ = 1 := by rw [hRi, mul_one, hLi]

theorem fieldLayerSequence_conjugate_mem
    (layers : List (FieldLayer (K := K) n dim q)) (S : Finset (Fin n))
    {O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) S) :
    fieldLayerSequenceEval layers * O * fieldLayerSequenceInv layers ∈
      supportedSpan (K := K) (fieldLayerSequenceCone layers S) := by
  induction layers generalizing S O with
  | nil => simpa [fieldLayerSequenceEval, fieldLayerSequenceInv, fieldLayerSequenceCone] using hO
  | cons L layers ih =>
      have hinner := L.conjugate_mem_supportedSpan S hO
      have houter := ih (L.lightCone S) hinner
      simpa only [fieldLayerSequenceEval, fieldLayerSequenceInv, fieldLayerSequenceCone,
        mul_assoc] using houter

theorem fieldLayerSequence_inverse_conjugate_mem
    (layers : List (FieldLayer (K := K) n dim q)) (S : Finset (Fin n))
    {O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) S) :
    fieldLayerSequenceInv layers * O * fieldLayerSequenceEval layers ∈
      supportedSpan (K := K) (fieldLayerSequenceBackwardCone layers S) := by
  induction layers generalizing S O with
  | nil =>
      simpa [fieldLayerSequenceEval, fieldLayerSequenceInv, fieldLayerSequenceBackwardCone] using hO
  | cons L layers ih =>
      have hinner := ih S hO
      have houter := L.inverse_conjugate_mem_supportedSpan
        (fieldLayerSequenceBackwardCone layers S) hinner
      simpa only [fieldLayerSequenceEval, fieldLayerSequenceInv,
        fieldLayerSequenceBackwardCone, mul_assoc] using houter

theorem fieldLayerSequenceCone_card_le (layers : List (FieldLayer (K := K) n dim q))
    (S : Finset (Fin n)) (hq : 1 ≤ q) :
    (fieldLayerSequenceCone layers S).card ≤ q ^ layers.length * S.card := by
  induction layers generalizing S with
  | nil => simp [fieldLayerSequenceCone]
  | cons L layers ih =>
      calc
        (fieldLayerSequenceCone (L :: layers) S).card =
            (fieldLayerSequenceCone layers (L.lightCone S)).card := rfl
        _ ≤ q ^ layers.length * (L.lightCone S).card := ih (L.lightCone S)
        _ ≤ q ^ layers.length * (q * S.card) :=
          Nat.mul_le_mul_left _ (L.lightCone_card_le S hq)
        _ = q ^ (L :: layers).length * S.card := by
          simp only [List.length_cons, pow_succ]
          ring

theorem fieldLayerSequenceBackwardCone_card_le
    (layers : List (FieldLayer (K := K) n dim q)) (S : Finset (Fin n)) (hq : 1 ≤ q) :
    (fieldLayerSequenceBackwardCone layers S).card ≤ q ^ layers.length * S.card := by
  induction layers generalizing S with
  | nil => simp [fieldLayerSequenceBackwardCone]
  | cons L layers ih =>
      calc
        (fieldLayerSequenceBackwardCone (L :: layers) S).card =
            (L.lightCone (fieldLayerSequenceBackwardCone layers S)).card := rfl
        _ ≤ q * (fieldLayerSequenceBackwardCone layers S).card :=
          L.lightCone_card_le _ hq
        _ ≤ q * (q ^ layers.length * S.card) := Nat.mul_le_mul_left q (ih S)
        _ = q ^ (L :: layers).length * S.card := by
          simp only [List.length_cons, pow_succ]
          ring

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_FieldLightCone

/- LocalScalarCoordinates -/
section Merged_LocalScalarCoordinates
/-!
# Actual local matrix coordinates and scalar-extension support

The polynomial presentation uses coefficients of the standard local matrix
basis. This module binds that formula to the original complex tensor embedding
and to the supported span after any algebraic evaluation into an extension field.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix

variable {n : ℕ} {dim : Fin n → ℕ}

theorem matrix_map_self {ι κ : Type*} (A : Matrix ι κ ℂ) :
    A.map (algebraMap ℂ ℂ) = A := by
  ext i j
  simp

theorem matrix_eq_sum_smul_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    A = ∑ a, ∑ b, A a b • Matrix.single a b (1 : ℂ) := by
  classical
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
    (Matrix.matrix_eq_sum_single A)

private theorem localEmbedLinearMap_apply (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) :
    (localEmbedLinearMap S) A = localEmbed S A := rfl

/-- At complex points the coefficient formula is precisely the original embedding. -/
theorem coefficientEmbed_complex (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) : coefficientEmbed S A = localEmbed S A := by
  classical
  have hmap := congrArg (localEmbedLinearMap (dim := dim) S)
    (matrix_eq_sum_smul_single A)
  have hmap' : localEmbed S A =
      ∑ a, ∑ b, A a b • localEmbed S (Matrix.single a b (1 : ℂ)) := by
    simpa only [map_sum, map_smul, localEmbedLinearMap_apply] using hmap
  calc
    coefficientEmbed S A =
        ∑ a, ∑ b, A a b • localEmbed S (Matrix.single a b (1 : ℂ)) := by
      simp only [coefficientEmbed, matrix_map_self]
    _ = localEmbed S A := hmap'.symm

theorem coefficientEmbed_naturality {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (S : Finset (Fin n))
    (M : Matrix (LocalBasis dim S) (LocalBasis dim S) A) (φ : A →ₐ[ℂ] B) :
    (coefficientEmbed S M).map φ = coefficientEmbed S (M.map φ) := by
  classical
  ext x y
  simp only [coefficientEmbed, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, φ.commutes]

variable {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]

/-- Every arbitrary local extension-field matrix has genuine supported-span membership. -/
theorem coefficientEmbed_mem_supportedSpan (S : Finset (Fin n))
    (A : Matrix (LocalBasis dim S) (LocalBasis dim S) 𝕂) :
    coefficientEmbed S A ∈ supportedSpan (K := 𝕂) S := by
  classical
  unfold coefficientEmbed
  apply (supportedSpan (K := 𝕂) S).sum_mem
  intro a _ha
  apply (supportedSpan (K := 𝕂) S).sum_mem
  intro b _hb
  apply (supportedSpan (K := 𝕂) S).smul_mem
  exact constant_mem_supportedSpan (K := 𝕂) ⟨Matrix.single a b (1 : ℂ), rfl⟩

/-- Polynomial gate evaluation lands in the concrete supported span at every field point. -/
theorem physicalGatePolynomial_map_mem_supportedSpan {ℓ g h : ℕ}
    (support : GateIndex n h → Finset (Fin n)) (p : GateIndex n h) (inverse : Bool)
    (φ : CircuitPolynomial (K := ℓ) (g := g) (dim := dim) support →ₐ[ℂ] 𝕂) :
    (physicalGatePolynomial (K := ℓ) (g := g) (dim := dim) support p inverse).map φ ∈
      supportedSpan (K := 𝕂) (support p) := by
  rw [physicalGatePolynomial, coefficientEmbed_naturality]
  exact coefficientEmbed_mem_supportedSpan _ _

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_LocalScalarCoordinates

/- PauliConjugation -/
section Merged_PauliConjugation
/-!
# A concrete one-block Pauli compression gate

A normalized sum of anticommuting Hermitian involutions conjugates one into
the other. Applying this once, or twice inside the same local matrix, gives a
single allowed gate on any nonempty Pauli block. No qubit or auxiliary register
is removed, and no internal factor is counted as an additional circuit layer.
-/

noncomputable section

namespace CriticalDepth

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def involutionBisector (P Q : Operator ι) : Operator ι :=
  rationalScale 1 • (P + Q)

theorem involutionBisector_selfAdjoint {P Q : Operator ι}
    (hP : star P = P) (hQ : star Q = Q) :
    star (involutionBisector P Q) = involutionBisector P Q := by
  simp [involutionBisector, star_smul, hP, hQ, star_rationalScale]

theorem involutionBisector_sq {P Q : Operator ι}
    (hP : P * P = 1) (hQ : Q * Q = 1) (hanti : P * Q = -(Q * P)) :
    involutionBisector P Q * involutionBisector P Q = 1 := by
  have ha : (rationalScale 1 * rationalScale 1) * (2 : ℂ) = 1 := by
    have h := rationalScale_sq_mul 1
    norm_num [pow_two] at h
    exact h
  have hsum : (P + Q) * (P + Q) = (2 : ℂ) • (1 : Operator ι) := by
    calc
      (P + Q) * (P + Q) = P * P + (P * Q + Q * P) + Q * Q := by noncomm_ring
      _ = 1 + 0 + 1 := by rw [hP, hQ, hanti, neg_add_cancel]
      _ = (2 : ℂ) • (1 : Operator ι) := by simp [two_smul]
  calc
    involutionBisector P Q * involutionBisector P Q =
        (rationalScale 1 * rationalScale 1) • ((P + Q) * (P + Q)) := by
      simp only [involutionBisector, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (rationalScale 1 * rationalScale 1) • ((2 : ℂ) • (1 : Operator ι)) := by rw [hsum]
    _ = 1 := by rw [smul_smul, ha, one_smul]

theorem involutionBisector_isUnitary {P Q : Operator ι}
    (hPself : star P = P) (hQself : star Q = Q)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hanti : P * Q = -(Q * P)) :
    IsUnitary (involutionBisector P Q) := by
  constructor
  · rw [involutionBisector_selfAdjoint hPself hQself,
      involutionBisector_sq hP hQ hanti]
  · rw [involutionBisector_selfAdjoint hPself hQself,
      involutionBisector_sq hP hQ hanti]

theorem involutionBisector_conjugates {P Q : Operator ι}
    (hP : P * P = 1) (hQ : Q * Q = 1) (hanti : P * Q = -(Q * P)) :
    involutionBisector P Q * P * involutionBisector P Q = Q := by
  have hraw : (P + Q) * P = Q * (P + Q) := by
    rw [add_mul, mul_add, hP, hQ]
    exact add_comm _ _
  have hinter : involutionBisector P Q * P = Q * involutionBisector P Q := by
    dsimp [involutionBisector]
    rw [smul_mul_assoc, mul_smul_comm, hraw]
  calc
    involutionBisector P Q * P * involutionBisector P Q =
        Q * (involutionBisector P Q * involutionBisector P Q) := by
      rw [hinter, mul_assoc]
    _ = Q := by rw [involutionBisector_sq hP hQ hanti, mul_one]

theorem unitary_mul {U V : Operator ι} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  constructor
  · rw [star_mul]
    calc
      star V * star U * (U * V) = star V * (star U * U) * V := by
        simp only [mul_assoc]
      _ = 1 := by rw [hU.1, mul_one, hV.1]
  · rw [star_mul]
    calc
      U * V * (star V * star U) = U * (V * star V) * star U := by
        simp only [mul_assoc]
      _ = 1 := by rw [hV.2, mul_one, hU.2]

namespace Manuscript

variable {n : ℕ}

def singleSitePauli (j : Fin n) (a : SinglePauli) : Fin n → SinglePauli :=
  fun i => if i = j then a else .I

theorem singleSitePauli_supportedOn (G : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ G) (a : SinglePauli) :
    SupportedOn (pauliMatrix (0 : Fin 4) (singleSitePauli j a)) G := by
  classical
  apply pauliMatrix_supportedOn_of_outside_identity
  intro i hi
  have hij : i ≠ j := by
    intro hij
    subst i
    exact hi hj
  simp [singleSitePauli, hij]

theorem unphased_pauliMatrix_anticommute_single
    (p : Fin n → SinglePauli) (j : Fin n) (a : SinglePauli)
    (hp : p j ≠ .I) (ha : a ≠ .I) (hne : p j ≠ a) :
    pauliMatrix (0 : Fin 4) p * pauliMatrix (0 : Fin 4) (singleSitePauli j a) =
      -(pauliMatrix (0 : Fin 4) (singleSitePauli j a) * pauliMatrix (0 : Fin 4) p) := by
  classical
  have hs : (∏ i, (p i).commutationSign (singleSitePauli j a i)) = -1 := by
    calc
      (∏ i, (p i).commutationSign (singleSitePauli j a i)) =
          (p j).commutationSign a := by
        rw [Finset.prod_eq_single j]
        · simp [singleSitePauli]
        · intro i _hi hij
          simp [singleSitePauli, hij, SinglePauli.commutationSign]
        · simp
      _ = -1 := by simp [SinglePauli.commutationSign, hp, ha, hne]
  simpa only [hs, neg_one_smul] using
    unphased_pauliMatrix_commutation p (singleSitePauli j a)

theorem SupportedOn.involutionBisector {dim : Fin n → ℕ}
    {P Q : Operator (PhysicalBasis n dim)} {G : Finset (Fin n)}
    (hP : SupportedOn P G) (hQ : SupportedOn Q G) :
    SupportedOn (involutionBisector P Q) G := by
  exact (hP.add hQ).smul (rationalScale 1)

/-- A single matrix supported on G compresses its nontrivial Pauli to one Z. -/
theorem pauli_group_to_single_site
    (G : Finset (Fin n)) (p : Fin n → SinglePauli)
    (hout : ∀ i, i ∉ G → p i = .I) (j : Fin n) (hj : j ∈ G) (hpj : p j ≠ .I) :
    ∃ U : Operator (QubitBasis n), IsUnitary U ∧ SupportedOn U G ∧
      U * pauliMatrix (0 : Fin 4) p * U.conjTranspose =
        pauliMatrix (0 : Fin 4) (singleSitePauli j .Z) := by
  classical
  let P : Operator (QubitBasis n) := pauliMatrix (0 : Fin 4) p
  let Z : Operator (QubitBasis n) := pauliMatrix (0 : Fin 4) (singleSitePauli j .Z)
  have hPself : star P = P := unphased_pauliMatrix_selfAdjoint p
  have hZself : star Z = Z := unphased_pauliMatrix_selfAdjoint (singleSitePauli j .Z)
  have hPsq : P * P = 1 := unphased_pauliMatrix_sq p
  have hZsq : Z * Z = 1 := unphased_pauliMatrix_sq (singleSitePauli j .Z)
  have hPsupport : SupportedOn P G := pauliMatrix_supportedOn_of_outside_identity G p hout
  have hZsupport : SupportedOn Z G := singleSitePauli_supportedOn G j hj .Z
  by_cases hpZ : p j = .Z
  · let Q : Operator (QubitBasis n) := pauliMatrix (0 : Fin 4) (singleSitePauli j .X)
    have hQself : star Q = Q := unphased_pauliMatrix_selfAdjoint (singleSitePauli j .X)
    have hQsq : Q * Q = 1 := unphased_pauliMatrix_sq (singleSitePauli j .X)
    have hQsupport : SupportedOn Q G := singleSitePauli_supportedOn G j hj .X
    have hPQ : P * Q = -(Q * P) := by
      apply unphased_pauliMatrix_anticommute_single p j .X hpj (by decide)
      simp [hpZ]
    have hQZ : Q * Z = -(Z * Q) := by
      apply unphased_pauliMatrix_anticommute_single (singleSitePauli j .X) j .Z
      · simp [singleSitePauli]
      · decide
      · simp [singleSitePauli]
    let H1 := involutionBisector P Q
    let H2 := involutionBisector Q Z
    have hH1self : star H1 = H1 := involutionBisector_selfAdjoint hPself hQself
    have hH2self : star H2 = H2 := involutionBisector_selfAdjoint hQself hZself
    have hH1 : IsUnitary H1 := involutionBisector_isUnitary hPself hQself hPsq hQsq hPQ
    have hH2 : IsUnitary H2 := involutionBisector_isUnitary hQself hZself hQsq hZsq hQZ
    have h1 : H1 * P * H1 = Q := involutionBisector_conjugates hPsq hQsq hPQ
    have h2 : H2 * Q * H2 = Z := involutionBisector_conjugates hQsq hZsq hQZ
    refine ⟨H2 * H1, unitary_mul hH2 hH1,
      (hQsupport.involutionBisector hZsupport).mul_same
        (hPsupport.involutionBisector hQsupport), ?_⟩
    change (H2 * H1) * P * star (H2 * H1) = Z
    rw [star_mul, hH1self, hH2self]
    calc
      (H2 * H1) * P * (H1 * H2) = H2 * (H1 * P * H1) * H2 := by
        simp only [mul_assoc]
      _ = Z := by rw [h1, h2]
  · have hPZ : P * Z = -(Z * P) :=
      unphased_pauliMatrix_anticommute_single p j .Z hpj (by decide) hpZ
    let H := involutionBisector P Z
    have hHself : star H = H := involutionBisector_selfAdjoint hPself hZself
    refine ⟨H, involutionBisector_isUnitary hPself hZself hPsq hZsq hPZ,
      hPsupport.involutionBisector hZsupport, ?_⟩
    change H * P * star H = Z
    rw [hHself]
    exact involutionBisector_conjugates hPsq hZsq hPZ

end Manuscript
end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_PauliConjugation

/- StabilizerWitness -/
section Merged_StabilizerWitness
/-!
# A minimum-weight logical Pauli from the original stabilizer-code hypotheses

The Pauli witness is derived from an arbitrary undetectable supported operator
using the concrete Pauli span. It is not an additional premise. The stabilizer
fixed-space equality is then used to obtain actual code preservation.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Kronecker BigOperators

variable {n K g d : ℕ} {dim : Fin n → ℕ}

def gaugeOnlyComplexSubmodule (C : Code n dim K g) :
    Submodule ℂ (Operator (PhysicalBasis n dim)) where
  carrier := {O | GaugeOnly C O}
  zero_mem' := by
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    rintro A B ⟨MA, hA⟩ ⟨MB, hB⟩
    refine ⟨MA + MB, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB, Matrix.kronecker_add]
  smul_mem' := by
    rintro z A ⟨M, hM⟩
    refine ⟨z • M, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hM, Matrix.kronecker_smul]

def pauliSupport (p : Fin n → SinglePauli) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≠ .I

theorem pauliSupport_subset_of_outside_identity
    (S : Finset (Fin n)) (p : Fin n → SinglePauli)
    (hout : ∀ i, i ∉ S → p i = .I) : pauliSupport p ⊆ S := by
  intro i hi
  by_contra hiS
  exact (Finset.mem_filter.mp hi).2 (hout i hiS)

theorem pauliMatrix_supportedOn_pauliSupport (p : Fin n → SinglePauli) :
    SupportedOn (pauliMatrix (0 : Fin 4) p) (pauliSupport p) := by
  apply pauliMatrix_supportedOn_of_outside_identity
  intro i hi
  by_contra hp
  exact hi (by simp [pauliSupport, hp])

theorem actualDistance_exists_nongauge_unphasedPauli
    (C : Code n (fun _ => 2) K g) (hdistance : HasActualDistance C d) :
    ∃ p : Fin n → SinglePauli, (pauliSupport p).card = d ∧
      ¬ GaugeOnly C (pauliMatrix (0 : Fin 4) p) := by
  classical
  obtain ⟨hdetect, S, hS, O, hOsupported, hOnongauge⟩ := hdistance
  obtain ⟨A, hAencoding⟩ := hOsupported
  have hex : ∃ p : S → SinglePauli,
      ¬ GaugeOnly C (pauliMatrix (0 : Fin 4) (extendLocalPauli S p)) := by
    by_contra hn
    have hall : ∀ p : S → SinglePauli,
        GaugeOnly C (pauliMatrix (0 : Fin 4) (extendLocalPauli S p)) := by
      intro p
      by_contra hp
      exact hn ⟨p, hp⟩
    let B : Submodule ℂ (Operator (LocalBasis (fun _ : Fin n => 2) S)) :=
      (gaugeOnlyComplexSubmodule C).comap (localEmbedLinearMap S)
    have hspan : pauliTensorSpan S ≤ B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      change GaugeOnly C (localEmbed S (tensorPauli p))
      rw [← pauliMatrix_extendLocalPauli_eq_localEmbed S p]
      exact hall p
    rw [tensorPauli_span_eq_top] at hspan
    have hA : A ∈ B := hspan (show A ∈ (⊤ : Submodule ℂ _) by trivial)
    change GaugeOnly C (localEmbed S A) at hA
    apply hOnongauge
    simpa only [hAencoding] using hA
  obtain ⟨p, hp⟩ := hex
  let pfull : Fin n → SinglePauli := extendLocalPauli S p
  have hout : ∀ i, i ∉ S → pfull i = .I := by
    intro i hi
    simp [pfull, extendLocalPauli, hi]
  have hsubset : pauliSupport pfull ⊆ S :=
    pauliSupport_subset_of_outside_identity S pfull hout
  have hle : (pauliSupport pfull).card ≤ d := by
    simpa only [hS] using Finset.card_le_card hsubset
  have hge : d ≤ (pauliSupport pfull).card := by
    by_contra hn
    have hlt : (pauliSupport pfull).card < d := by omega
    apply hp
    exact hdetect (pauliSupport pfull) hlt (pauliMatrix (0 : Fin 4) pfull)
      (pauliMatrix_supportedOn_pauliSupport pfull)
  exact ⟨pfull, Nat.le_antisymm hle hge, hp⟩

/-- Every encoding column belongs to the encoded range, with an explicit coordinate vector. -/
theorem encoding_column_mem_range (C : Code n dim K g) (j : Fin K × Fin g) :
    (fun x => C.encoding x j) ∈ Set.range (fun v => C.encoding.mulVec v) := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  funext x
  simp [Matrix.mulVec, dotProduct, mul_ite]

theorem encoding_fixed_of_fixedSpace
    (C : Code n dim K g)
    (S : Subgroup (Matrix.unitaryGroup (PhysicalBasis n dim) ℂ))
    (hspace : Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, (U : Operator (PhysicalBasis n dim)).mulVec v = v})
    (U : Matrix.unitaryGroup (PhysicalBasis n dim) ℂ) (hUS : U ∈ S) :
    (U : Operator (PhysicalBasis n dim)) * C.encoding = C.encoding := by
  ext x j
  have hcol := encoding_column_mem_range C j
  rw [hspace] at hcol
  have hh := congrFun (hcol U hUS) x
  change ((U : Operator (PhysicalBasis n dim)) * C.encoding) x j = C.encoding x j at hh
  exact hh

theorem encoding_adjoint_fixed_of_fixed
    (C : Code n dim K g) (U : Operator (PhysicalBasis n dim))
    (hU : IsUnitary U) (hfix : U * C.encoding = C.encoding) :
    C.encoding.conjTranspose * U = C.encoding.conjTranspose := by
  have hh := congrArg Matrix.conjTranspose hfix
  have hstar : C.encoding.conjTranspose * U.conjTranspose = C.encoding.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul] using hh
  have hUleft : U.conjTranspose * U = 1 := hU.1
  calc
    C.encoding.conjTranspose * U = (C.encoding.conjTranspose * U.conjTranspose) * U := by
      rw [hstar]
    _ = C.encoding.conjTranspose := by rw [Matrix.mul_assoc, hUleft, Matrix.mul_one]

theorem gaugeOnly_of_compression_zero
    (C : Code n dim K g) (P : Operator (PhysicalBasis n dim))
    (hzero : C.encoding.conjTranspose * P * C.encoding = 0) : GaugeOnly C P := by
  refine ⟨0, ?_⟩
  rw [hzero]
  simp

theorem anticommuting_fixed_operator_gaugeOnly
    (C : Code n dim K g) (P U : Operator (PhysicalBasis n dim))
    (hU : IsUnitary U) (hfix : U * C.encoding = C.encoding)
    (hanti : U * P = -(P * U)) : GaugeOnly C P := by
  have hEfix := encoding_adjoint_fixed_of_fixed C U hU hfix
  have hneg : C.encoding.conjTranspose * P * C.encoding =
      -(C.encoding.conjTranspose * P * C.encoding) := by
    calc
      C.encoding.conjTranspose * P * C.encoding =
          (C.encoding.conjTranspose * U) * P * C.encoding := by rw [hEfix]
      _ = C.encoding.conjTranspose * (U * P) * C.encoding := by
        simp only [Matrix.mul_assoc]
      _ = -(C.encoding.conjTranspose * (P * U) * C.encoding) := by
        rw [hanti]
        simp only [Matrix.mul_neg, Matrix.neg_mul]
      _ = -(C.encoding.conjTranspose * P * C.encoding) := by
        simp only [Matrix.mul_assoc, hfix]
  apply gaugeOnly_of_compression_zero C P
  ext i j
  change (C.encoding.conjTranspose * P * C.encoding) i j = 0
  have hh := congrArg (fun A : Operator (Fin K × Fin g) => A i j) hneg
  change (C.encoding.conjTranspose * P * C.encoding) i j =
    -((C.encoding.conjTranspose * P * C.encoding) i j) at hh
  linear_combination (1 / 2 : ℂ) * hh

theorem pauli_commutes_stabilizer_of_nongauge
    {k : ℕ} (C : Code n (fun _ => 2) (2 ^ k) 1)
    (S : Subgroup (Matrix.unitaryGroup (QubitBasis n) ℂ))
    (hpauli : ∀ U ∈ S, IsPauli (U : Operator (QubitBasis n)))
    (hspace : Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, (U : Operator (QubitBasis n)).mulVec v = v})
    (p : Fin n → SinglePauli) (hnongauge : ¬ GaugeOnly C (pauliMatrix (0 : Fin 4) p)) :
    ∀ U ∈ S, (U : Operator (QubitBasis n)) * pauliMatrix (0 : Fin 4) p =
      pauliMatrix (0 : Fin 4) p * (U : Operator (QubitBasis n)) := by
  intro U hUS
  obtain ⟨a, q, hU⟩ := hpauli U hUS
  have hcases := pauliMatrix_commute_or_anticommute a (0 : Fin 4) q p
  rw [← hU] at hcases
  rcases hcases with hcomm | hanti
  · exact hcomm
  · exact False.elim (hnongauge (anticommuting_fixed_operator_gaugeOnly C
      (pauliMatrix (0 : Fin 4) p) (U : Operator (QubitBasis n))
      ⟨U.2.1, U.2.2⟩ (encoding_fixed_of_fixedSpace C S hspace U hUS) hanti))

theorem code_preservation_of_stabilizer_commutation
    (C : Code n dim K g)
    (S : Subgroup (Matrix.unitaryGroup (PhysicalBasis n dim) ℂ))
    (hspace : Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, (U : Operator (PhysicalBasis n dim)).mulVec v = v})
    (P : Operator (PhysicalBasis n dim))
    (hcomm : ∀ U ∈ S, (U : Operator (PhysicalBasis n dim)) * P =
      P * (U : Operator (PhysicalBasis n dim))) :
    P * C.encoding = C.encoding * (C.encoding.conjTranspose * P * C.encoding) := by
  classical
  have hcolrange : ∀ j : Fin K × Fin g,
      ∃ v : (Fin K × Fin g) → ℂ, C.encoding.mulVec v = fun x => (P * C.encoding) x j := by
    intro j
    have hfixed : (fun x => (P * C.encoding) x j) ∈
        {v | ∀ U ∈ S, (U : Operator (PhysicalBasis n dim)).mulVec v = v} := by
      intro U hUS
      have hfix := encoding_fixed_of_fixedSpace C S hspace U hUS
      have hm : (U : Operator (PhysicalBasis n dim)) * (P * C.encoding) = P * C.encoding := by
        calc
          (U : Operator (PhysicalBasis n dim)) * (P * C.encoding) =
              ((U : Operator (PhysicalBasis n dim)) * P) * C.encoding := by rw [Matrix.mul_assoc]
          _ = (P * (U : Operator (PhysicalBasis n dim))) * C.encoding := by rw [hcomm U hUS]
          _ = P * C.encoding := by rw [Matrix.mul_assoc, hfix]
      funext x
      change ((U : Operator (PhysicalBasis n dim)) * (P * C.encoding)) x j =
        (P * C.encoding) x j
      rw [hm]
    rw [← hspace] at hfixed
    exact hfixed
  let Y : Operator (Fin K × Fin g) := fun i j => Classical.choose (hcolrange j) i
  have hPY : P * C.encoding = C.encoding * Y := by
    ext x j
    have hh := congrFun (Classical.choose_spec (hcolrange j)) x
    change (C.encoding * Y) x j = (P * C.encoding) x j at hh
    exact hh.symm
  have hY : Y = C.encoding.conjTranspose * P * C.encoding := by
    calc
      Y = (C.encoding.conjTranspose * C.encoding) * Y := by rw [C.isometry]; simp
      _ = C.encoding.conjTranspose * (C.encoding * Y) := by rw [Matrix.mul_assoc]
      _ = C.encoding.conjTranspose * (P * C.encoding) := by rw [← hPY]
      _ = C.encoding.conjTranspose * P * C.encoding := by rw [Matrix.mul_assoc]
  rw [hPY, hY]

def subspaceLogicalMatrix (C : Code n dim K 1) (P : Operator (PhysicalBasis n dim)) :
    Operator (Fin K) :=
  fun i j => (C.encoding.conjTranspose * P * C.encoding) (i, 0) (j, 0)

theorem subspaceCompression_eq_kronecker
    (C : Code n dim K 1) (P : Operator (PhysicalBasis n dim)) :
    C.encoding.conjTranspose * P * C.encoding =
      subspaceLogicalMatrix C P ⊗ₖ (1 : Operator (Fin 1)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst a
  subst b
  simp [subspaceLogicalMatrix, Matrix.kronecker_apply]

theorem codeCompression_selfAdjoint
    (C : Code n dim K g) (P : Operator (PhysicalBasis n dim))
    (hself : P.conjTranspose = P) :
    (C.encoding.conjTranspose * P * C.encoding).conjTranspose =
      C.encoding.conjTranspose * P * C.encoding := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hself, Matrix.mul_assoc]

theorem codeCompression_sq_of_preserving
    (C : Code n dim K g) (P : Operator (PhysicalBasis n dim))
    (hsq : P * P = 1)
    (hpreserve : P * C.encoding =
      C.encoding * (C.encoding.conjTranspose * P * C.encoding)) :
    (C.encoding.conjTranspose * P * C.encoding) *
      (C.encoding.conjTranspose * P * C.encoding) = 1 := by
  let Q : Operator (Fin K × Fin g) := C.encoding.conjTranspose * P * C.encoding
  have hp : P * C.encoding = C.encoding * Q := hpreserve
  change Q * Q = 1
  calc
    Q * Q = (C.encoding.conjTranspose * P) * (C.encoding * Q) := by
      dsimp [Q]
      simp only [Matrix.mul_assoc]
    _ = (C.encoding.conjTranspose * P) * (P * C.encoding) := by rw [← hp]
    _ = C.encoding.conjTranspose * (P * P) * C.encoding := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hsq, Matrix.mul_one, C.isometry]

theorem subspaceLogicalMatrix_selfAdjoint
    (C : Code n dim K 1) (P : Operator (PhysicalBasis n dim))
    (hself : P.conjTranspose = P) :
    (subspaceLogicalMatrix C P).conjTranspose = subspaceLogicalMatrix C P := by
  ext i j
  have hh := congrArg (fun A : Operator (Fin K × Fin 1) => A (i, 0) (j, 0))
    (codeCompression_selfAdjoint C P hself)
  simpa only [subspaceLogicalMatrix, Matrix.conjTranspose_apply] using hh

theorem subspaceLogicalMatrix_sq_of_preserving
    (C : Code n dim K 1) (P : Operator (PhysicalBasis n dim))
    (hsq : P * P = 1)
    (hpreserve : P * C.encoding =
      C.encoding * (C.encoding.conjTranspose * P * C.encoding)) :
    subspaceLogicalMatrix C P * subspaceLogicalMatrix C P = 1 := by
  have hc := codeCompression_sq_of_preserving C P hsq hpreserve
  simp only [subspaceCompression_eq_kronecker C P] at hc
  rw [← Matrix.mul_kronecker_mul (subspaceLogicalMatrix C P) (subspaceLogicalMatrix C P)
    (1 : Operator (Fin 1)) (1 : Operator (Fin 1))] at hc
  simp only [one_mul] at hc
  ext i j
  have hh := congrArg (fun A : Operator (Fin K × Fin 1) => A (i, 0) (j, 0)) hc
  simpa [Matrix.kronecker_apply, Matrix.one_apply] using hh

theorem subspaceLogicalMatrix_nonscalar_of_nongauge
    (C : Code n dim K 1) (P : Operator (PhysicalBasis n dim))
    (hnongauge : ¬ GaugeOnly C P) : ¬ IsScalar (subspaceLogicalMatrix C P) := by
  rintro ⟨z, hz⟩
  apply hnongauge
  refine ⟨z • (1 : Operator (Fin 1)), ?_⟩
  calc
    C.encoding.conjTranspose * P * C.encoding =
        subspaceLogicalMatrix C P ⊗ₖ (1 : Operator (Fin 1)) :=
      subspaceCompression_eq_kronecker C P
    _ = (z • (1 : Operator (Fin K))) ⊗ₖ (1 : Operator (Fin 1)) := by rw [hz]
    _ = (1 : Operator (Fin K)) ⊗ₖ (z • (1 : Operator (Fin 1))) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      change (z * (1 : Operator (Fin K)) i j) * (1 : Operator (Fin 1)) a b =
        (1 : Operator (Fin K)) i j * (z * (1 : Operator (Fin 1)) a b)
      ring

theorem subspaceLogicalMatrix_implements_of_preserving
    (C : Code n dim K 1) (P : Operator (PhysicalBasis n dim))
    (hunitary : IsUnitary (subspaceLogicalMatrix C P))
    (hpreserve : P * C.encoding =
      C.encoding * (C.encoding.conjTranspose * P * C.encoding)) :
    Implements C P (subspaceLogicalMatrix C P) := by
  refine ⟨hunitary, 1, ?_, ?_⟩
  · constructor <;> simp
  · exact hpreserve.trans
      (congrArg (fun A : Operator (Fin K × Fin 1) => C.encoding * A)
        (subspaceCompression_eq_kronecker C P))

/--
The minimum-weight nonscalar logical Pauli follows from the original actual
distance and stabilizer fixed-space hypotheses. No Pauli witness, preservation
predicate, or desired logical action is supplied as an extra hypothesis.
-/
theorem stabilizer_actualDistance_logicalPauli
    {k : ℕ} (C : Code n (fun _ => 2) (2 ^ k) 1)
    (hstabilizer : IsStabilizer C) (hdistance : HasActualDistance C d) :
    ∃ (p : Fin n → SinglePauli) (W : Operator (Fin (2 ^ k))),
      (pauliSupport p).card = d ∧
      Implements C (pauliMatrix (0 : Fin 4) p) W ∧
      IsUnitary W ∧ W.conjTranspose = W ∧ W * W = 1 ∧ ¬ IsScalar W := by
  classical
  obtain ⟨p, hcard, hnongauge⟩ := actualDistance_exists_nongauge_unphasedPauli C hdistance
  obtain ⟨S, hpauli, hspace⟩ := hstabilizer
  let P : Operator (QubitBasis n) := pauliMatrix (0 : Fin 4) p
  have hcomm := pauli_commutes_stabilizer_of_nongauge C S hpauli hspace p hnongauge
  have hpreserve := code_preservation_of_stabilizer_commutation C S hspace P hcomm
  have hself : (subspaceLogicalMatrix C P).conjTranspose = subspaceLogicalMatrix C P :=
    subspaceLogicalMatrix_selfAdjoint C P (unphased_pauliMatrix_selfAdjoint p)
  have hsq : subspaceLogicalMatrix C P * subspaceLogicalMatrix C P = 1 :=
    subspaceLogicalMatrix_sq_of_preserving C P (unphased_pauliMatrix_sq p) hpreserve
  have hunitary : IsUnitary (subspaceLogicalMatrix C P) := by
    constructor
    · change (subspaceLogicalMatrix C P).conjTranspose * subspaceLogicalMatrix C P = 1
      rw [hself, hsq]
    · change subspaceLogicalMatrix C P * (subspaceLogicalMatrix C P).conjTranspose = 1
      rw [hself, hsq]
  have hnonscalar := subspaceLogicalMatrix_nonscalar_of_nongauge C P hnongauge
  exact ⟨p, subspaceLogicalMatrix C P, hcard,
    subspaceLogicalMatrix_implements_of_preserving C P hunitary hpreserve,
    hunitary, hself, hsq, hnonscalar⟩

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_StabilizerWitness

/- CircuitSolutions -/
section Merged_CircuitSolutions
/-!
# Field-valued solutions of the actual circuit presentation

Every relation below is obtained by evaluating a generator of the defining
ideal. Physical inverse pairs, the two encoded intertwining equations, and
concrete tensor-support membership are proved from that presentation.
No inverse equation for the unembedded local matrices is asserted.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped BigOperators Kronecker

section MatrixEvaluation

variable {A B : Type*} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)

theorem solutionMap_mul {ι κ μ : Type*} [Fintype κ]
    (M : Matrix ι κ A) (N : Matrix κ μ A) :
    (M * N).map φ = M.map φ * N.map φ := by
  ext i j
  change φ (∑ k, M i k * N k j) = ∑ k, φ (M i k) * φ (N k j)
  simp only [map_sum, map_mul]

theorem solutionMap_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι A).map φ = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, hij]

theorem solutionMap_kronecker {ι κ μ ν : Type*}
    (M : Matrix ι κ A) (N : Matrix μ ν A) :
    (M ⊗ₖ N).map φ = M.map φ ⊗ₖ N.map φ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact map_mul φ (M i j) (N a b)

theorem solutionMap_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (matrices : List (Matrix ι ι A)) :
    matrices.prod.map φ = (matrices.map fun M => M.map φ).prod := by
  induction matrices with
  | nil => simpa only [List.prod_nil, List.map_nil] using solutionMap_one φ
  | cons M matrices ih =>
      simpa only [List.prod_cons, List.map_cons, solutionMap_mul, ih]

end MatrixEvaluation

section Solutions

variable {n ℓ g h : ℕ} {dim : Fin n → ℕ}
variable (C : Code n dim ℓ g)
variable (support : GateIndex n h → Finset (Fin n))
variable {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]
variable (ψ : CircuitCoordinateRing (C := C) (support := support) →ₐ[ℂ] 𝕂)

/-- The presentation has finitely many matrix-entry variables. -/
instance circuitCoordinateRing_isNoetherianRing :
    IsNoetherianRing (CircuitCoordinateRing (C := C) (support := support)) := by
  classical
  unfold CircuitCoordinateRing
  infer_instance

/-- Pull a coordinate-ring point back to the polynomial presentation. -/
def circuitPointMap :
    CircuitPolynomial (dim := dim) (K := ℓ) (g := g) support →ₐ[ℂ] 𝕂 :=
  ψ.comp (Ideal.Quotient.mkₐ ℂ (circuitIdeal support C))

theorem circuitPointMap_relation
    (f : CircuitPolynomial (K := ℓ) (g := g) support)
    (hf : f ∈ circuitRelations support C) : circuitPointMap C support ψ f = 0 := by
  have hi : f ∈ circuitIdeal support C := Ideal.subset_span hf
  change ψ (Ideal.Quotient.mk (circuitIdeal support C) f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]

theorem circuitPointMap_matrixRelation {ι κ : Type*}
    (A B : Matrix ι κ (CircuitPolynomial (K := ℓ) (g := g) support))
    (hAB : matrixRelationEntries support A B ⊆ circuitRelations support C) :
    A.map (circuitPointMap C support ψ) = B.map (circuitPointMap C support ψ) := by
  ext i j
  change circuitPointMap C support ψ (A i j) = circuitPointMap C support ψ (B i j)
  have hf := circuitPointMap_relation C support ψ (A i j - B i j)
    (hAB ⟨(i, j), rfl⟩)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hf)

theorem circuitPointMap_inverseRelations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι (CircuitPolynomial (K := ℓ) (g := g) support))
    (hAB : inverseRelationEntries support A B ⊆ circuitRelations support C) :
    A.map (circuitPointMap C support ψ) * B.map (circuitPointMap C support ψ) = 1 ∧
      B.map (circuitPointMap C support ψ) * A.map (circuitPointMap C support ψ) = 1 := by
  constructor
  · have heq := circuitPointMap_matrixRelation C support ψ (A * B) 1
      (fun f hf => hAB (Set.mem_union_left _ hf))
    simpa only [solutionMap_mul, solutionMap_one] using heq
  · have heq := circuitPointMap_matrixRelation C support ψ (B * A) 1
      (fun f hf => hAB (Set.mem_union_right _ hf))
    simpa only [solutionMap_mul, solutionMap_one] using heq

private theorem physicalInverseRelations_subset (p : GateIndex n h) :
    inverseRelationEntries support (physicalGatePolynomial support p false)
      (physicalGatePolynomial support p true) ⊆ circuitRelations support C := by
  intro f hf
  have hf0 : f ∈ (⋃ p : GateIndex n h,
      inverseRelationEntries support (physicalGatePolynomial support p false)
        (physicalGatePolynomial support p true)) := Set.mem_iUnion.mpr ⟨p, hf⟩
  simp only [circuitRelations, Set.mem_union]
  tauto

private theorem logicalInverseRelations_subset :
    inverseRelationEntries support (logicalPolynomial support false)
      (logicalPolynomial support true) ⊆ circuitRelations support C := by
  intro f hf
  simp only [circuitRelations, Set.mem_union]
  tauto

private theorem gaugeInverseRelations_subset :
    inverseRelationEntries support (gaugePolynomial support false)
      (gaugePolynomial support true) ⊆ circuitRelations support C := by
  intro f hf
  simp only [circuitRelations, Set.mem_union]
  tauto

def solutionGate (p : GateIndex n h) (inverse : Bool) :
    Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) 𝕂 :=
  (physicalGatePolynomial support p inverse).map (circuitPointMap C support ψ)

def solutionLogical (inverse : Bool) : Matrix (Fin ℓ) (Fin ℓ) 𝕂 :=
  (logicalPolynomial support inverse).map (circuitPointMap C support ψ)

def solutionGauge (inverse : Bool) : Matrix (Fin g) (Fin g) 𝕂 :=
  (gaugePolynomial support inverse).map (circuitPointMap C support ψ)

def solutionTotal : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) 𝕂 :=
  (totalPolynomial support).map (circuitPointMap C support ψ)

def solutionInverseTotal : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) 𝕂 :=
  (inverseTotalPolynomial support).map (circuitPointMap C support ψ)

theorem solutionGate_inverse (p : GateIndex n h) :
    solutionGate C support ψ p false * solutionGate C support ψ p true = 1 ∧
      solutionGate C support ψ p true * solutionGate C support ψ p false = 1 := by
  exact circuitPointMap_inverseRelations C support ψ _ _
    (physicalInverseRelations_subset C support p)

theorem solutionLogical_inverse :
    solutionLogical C support ψ false * solutionLogical C support ψ true = 1 ∧
      solutionLogical C support ψ true * solutionLogical C support ψ false = 1 := by
  exact circuitPointMap_inverseRelations C support ψ _ _
    (logicalInverseRelations_subset C support)

theorem solutionGauge_inverse :
    solutionGauge C support ψ false * solutionGauge C support ψ true = 1 ∧
      solutionGauge C support ψ true * solutionGauge C support ψ false = 1 := by
  exact circuitPointMap_inverseRelations C support ψ _ _
    (gaugeInverseRelations_subset C support)

theorem solutionGate_mem_supportedSpan (p : GateIndex n h) (inverse : Bool) :
    solutionGate C support ψ p inverse ∈ supportedSpan (K := 𝕂) (support p) :=
  physicalGatePolynomial_map_mem_supportedSpan support p inverse (circuitPointMap C support ψ)

theorem circuitPointMap_constant {ι κ : Type*} (A : Matrix ι κ ℂ) :
    (A.map MvPolynomial.C).map (circuitPointMap C support ψ) =
      A.map (algebraMap ℂ 𝕂) := by
  ext i j
  exact (circuitPointMap C support ψ).commutes (A i j)

theorem solution_encoding :
    solutionTotal C support ψ * C.encoding.map (algebraMap ℂ 𝕂) =
      C.encoding.map (algebraMap ℂ 𝕂) *
        (solutionLogical C support ψ false ⊗ₖ solutionGauge C support ψ false) := by
  have hsub : matrixRelationEntries support
      (totalPolynomial support * C.encoding.map MvPolynomial.C)
      (C.encoding.map MvPolynomial.C *
        (logicalPolynomial support false ⊗ₖ gaugePolynomial support false)) ⊆
      circuitRelations support C := by
    intro f hf
    simp only [circuitRelations, Set.mem_union]
    tauto
  have heq := circuitPointMap_matrixRelation C support ψ _ _ hsub
  simpa only [solutionMap_mul, solutionMap_kronecker, circuitPointMap_constant,
    solutionTotal, solutionLogical, solutionGauge] using heq

theorem solution_encoding_dual :
    C.encoding.conjTranspose.map (algebraMap ℂ 𝕂) * solutionTotal C support ψ =
      (solutionLogical C support ψ false ⊗ₖ solutionGauge C support ψ false) *
        C.encoding.conjTranspose.map (algebraMap ℂ 𝕂) := by
  have hsub : matrixRelationEntries support
      (C.encoding.conjTranspose.map MvPolynomial.C * totalPolynomial support)
      ((logicalPolynomial support false ⊗ₖ gaugePolynomial support false) *
        C.encoding.conjTranspose.map MvPolynomial.C) ⊆ circuitRelations support C := by
    intro f hf
    simp only [circuitRelations, Set.mem_union]
    tauto
  have heq := circuitPointMap_matrixRelation C support ψ _ _ hsub
  simpa only [solutionMap_mul, solutionMap_kronecker, circuitPointMap_constant,
    solutionTotal, solutionLogical, solutionGauge] using heq

theorem solution_encoding_isometry :
    C.encoding.conjTranspose.map (algebraMap ℂ 𝕂) *
      C.encoding.map (algebraMap ℂ 𝕂) = 1 := by
  have heq := congrArg (fun A : Matrix (Fin ℓ × Fin g) (Fin ℓ × Fin g) ℂ =>
    A.map (algebraMap ℂ 𝕂)) C.isometry
  simpa only [constantMatrix_mul, constantMatrix_one] using heq

def solutionGateList : List (GateWithInverse (PhysicalBasis n dim) 𝕂) :=
  (executionGateIndices (n := n) (h := h)).map fun p =>
    (solutionGate C support ψ p false, solutionGate C support ψ p true)

theorem solutionTotal_eq_gatePairProduct :
    solutionTotal C support ψ = gatePairProduct (solutionGateList C support ψ).reverse := by
  unfold solutionTotal totalPolynomial gatePairProduct solutionGateList
  rw [solutionMap_list_prod]
  simp [solutionGate, List.map_reverse, List.map_map, Function.comp_def]

theorem solutionInverseTotal_eq_gatePairInverseProduct :
    solutionInverseTotal C support ψ =
      gatePairInverseProduct (solutionGateList C support ψ).reverse := by
  unfold solutionInverseTotal inverseTotalPolynomial gatePairInverseProduct solutionGateList
  rw [solutionMap_list_prod]
  simp [solutionGate, List.map_map, Function.comp_def]

theorem solutionTotal_inverse :
    solutionTotal C support ψ * solutionInverseTotal C support ψ = 1 ∧
      solutionInverseTotal C support ψ * solutionTotal C support ψ = 1 := by
  rw [solutionTotal_eq_gatePairProduct, solutionInverseTotal_eq_gatePairInverseProduct]
  apply gatePairProduct_mutual_inverse
  intro pair hp
  have hp' : ∃ p, (solutionGate C support ψ p false,
      solutionGate C support ψ p true) = pair := by
    obtain ⟨p, _hp, heq⟩ := List.mem_map.mp
      (show pair ∈ solutionGateList C support ψ from List.mem_reverse.mp hp)
    exact ⟨p, heq⟩
  obtain ⟨p, rfl⟩ := hp'
  exact solutionGate_inverse C support ψ p

end Solutions

section LayoutSolutions

variable {n ℓ g h q : ℕ} {dim : Fin n → ℕ}
variable (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
variable {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]

def layoutSupport : GateIndex n h → Finset (Fin n) := fun p => (L p.1).support p.2

/-- A field-valued layer with precisely the supplied physical support layout. -/
def solutionFieldLayer
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂)
    (layer : Fin h) : FieldLayer (K := 𝕂) n dim q where
  layout := L layer
  gate := fun i => (solutionGate C (layoutSupport L) ψ (layer, i) false,
    solutionGate C (layoutSupport L) ψ (layer, i) true)
  gate_locality := fun i => solutionGate_mem_supportedSpan C (layoutSupport L) ψ (layer, i) false
  inverse_locality := fun i => solutionGate_mem_supportedSpan C (layoutSupport L) ψ (layer, i) true
  inverse_identities := fun i => solutionGate_inverse C (layoutSupport L) ψ (layer, i)

theorem solutionFieldLayer_eval
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂)
    (layer : Fin h) :
    (solutionFieldLayer C L ψ layer).eval =
      (List.ofFn fun i => solutionGate C (layoutSupport L) ψ (layer, i) false).reverse.prod := by
  simp [FieldLayer.eval, gatePairProduct, solutionFieldLayer, List.map_reverse,
    Function.comp_def]

theorem solutionFieldLayer_evalInv
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂)
    (layer : Fin h) :
    (solutionFieldLayer C L ψ layer).evalInv =
      (List.ofFn fun i => solutionGate C (layoutSupport L) ψ (layer, i) true).prod := by
  simp [FieldLayer.evalInv, gatePairInverseProduct, solutionFieldLayer, Function.comp_def]

private theorem map_executionGateIndices {α : Type*} (f : GateIndex n h → α) :
    (executionGateIndices (n := n) (h := h)).map f =
      (List.ofFn fun layer : Fin h => List.ofFn fun i : Fin n => f (layer, i)).flatten := by
  simp [executionGateIndices, List.map_flatten, List.map_ofFn, Function.comp_def]

private theorem list_reverse_prod_flatten {M : Type*} [Monoid M] (lists : List (List M)) :
    lists.flatten.reverse.prod = (lists.map fun xs => xs.reverse.prod).reverse.prod := by
  induction lists with
  | nil => simp
  | cons xs lists ih => simp [List.reverse_append, List.prod_append, ih]

private theorem list_prod_flatten {M : Type*} [Monoid M] (lists : List (List M)) :
    lists.flatten.prod = (lists.map List.prod).prod := by
  induction lists with
  | nil => simp
  | cons xs lists ih => simp [List.prod_append, ih]

private theorem solution_fieldSequenceEval_eq_reverse_prod
    (layers : List (FieldLayer (K := 𝕂) n dim q)) :
    fieldLayerSequenceEval layers = (layers.map FieldLayer.eval).reverse.prod := by
  induction layers with
  | nil => simp [fieldLayerSequenceEval]
  | cons layer layers ih =>
      simp [fieldLayerSequenceEval, ih, List.reverse_cons, List.prod_append]

private theorem solution_fieldSequenceInv_eq_prod
    (layers : List (FieldLayer (K := 𝕂) n dim q)) :
    fieldLayerSequenceInv layers = (layers.map FieldLayer.evalInv).prod := by
  induction layers with
  | nil => simp [fieldLayerSequenceInv]
  | cons layer layers ih => simp [fieldLayerSequenceInv, ih]

/-- The polynomial total uses exactly the same layer and slot order as the
actual field-valued layer sequence. -/
theorem solutionTotal_eq_fieldLayerSequence
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂) :
    solutionTotal C (layoutSupport L) ψ =
      fieldLayerSequenceEval (List.ofFn (solutionFieldLayer C L ψ)) := by
  rw [solution_fieldSequenceEval_eq_reverse_prod]
  unfold solutionTotal totalPolynomial
  rw [solutionMap_list_prod]
  simp only [List.map_reverse, List.map_map]
  change ((executionGateIndices (n := n) (h := h)).map
    (fun p => solutionGate C (layoutSupport L) ψ p false)).reverse.prod = _
  rw [map_executionGateIndices, list_reverse_prod_flatten]
  simp only [List.map_ofFn, solutionFieldLayer_eval, Function.comp_def]

/-- The inverse polynomial total has the corresponding unreversed inverse
execution order. -/
theorem solutionInverseTotal_eq_fieldLayerSequence
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂) :
    solutionInverseTotal C (layoutSupport L) ψ =
      fieldLayerSequenceInv (List.ofFn (solutionFieldLayer C L ψ)) := by
  rw [solution_fieldSequenceInv_eq_prod]
  unfold solutionInverseTotal inverseTotalPolynomial
  rw [solutionMap_list_prod]
  simp only [List.map_map]
  change ((executionGateIndices (n := n) (h := h)).map
    (fun p => solutionGate C (layoutSupport L) ψ p true)).prod = _
  rw [map_executionGateIndices, list_prod_flatten]
  simp only [List.map_ofFn, solutionFieldLayer_evalInv, Function.comp_def]

end LayoutSolutions

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_CircuitSolutions

/- FieldLayerDerivative -/
section Merged_FieldLayerDerivative
/-!
# Concrete layer derivatives and the two-sided same-layer support endpoint

Disjoint gates in one layer do not enlarge one another's logarithmic insertions.
The derivative identities below use the actual gate/inverse lists and their
explicit physical execution order.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix

variable {K : Type*} [Field K] [Algebra ℂ K]
variable {n q : ℕ} {dim : Fin n → ℕ}

/-- A layer's own gate support is unchanged by its selective light cone. -/
theorem Layer.lightCone_support (L : Layer n dim q) (j : Fin n) :
    L.lightCone (L.support j) = L.support j := by
  classical
  apply le_antisymm
  · intro x hx
    rcases Finset.mem_union.mp hx with hxj | hxA
    · exact hxj
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxA
      have hact : ¬ Disjoint (L.support i) (L.support j) :=
        (Finset.mem_filter.mp hi).2
      by_cases hij : i = j
      · simpa only [hij] using hxi
      · exact False.elim (hact (L.disjoint i j hij))
  · exact Finset.subset_union_left

theorem FieldLayer.conjugate_gateSupport_mem (L : FieldLayer (K := K) n dim q)
    (j : Fin n) {O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) (L.layout.support j)) :
    L.eval * O * L.evalInv ∈ supportedSpan (K := K) (L.layout.support j) := by
  simpa only [FieldLayer.lightCone, Layer.lightCone_support] using
    L.conjugate_mem_supportedSpan (L.layout.support j) hO

theorem FieldLayer.inverse_conjugate_gateSupport_mem (L : FieldLayer (K := K) n dim q)
    (j : Fin n) {O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K}
    (hO : O ∈ supportedSpan (K := K) (L.layout.support j)) :
    L.evalInv * O * L.eval ∈ supportedSpan (K := K) (L.layout.support j) := by
  simpa only [FieldLayer.lightCone, Layer.lightCone_support] using
    L.inverse_conjugate_mem_supportedSpan (L.layout.support j) hO

theorem FieldLayer.backward_conjugated_logarithmic_gate_mem
    (L : FieldLayer (K := K) n dim q) (D : Derivation ℂ K K) (j : Fin n) :
    L.evalInv * (matrixDerivation D (L.gate j).1 * (L.gate j).2) * L.eval ∈
      supportedSpan (K := K) (L.layout.support j) := by
  exact L.inverse_conjugate_gateSupport_mem j (L.logarithmic_gate_mem D j)

private theorem conjugate_list_sum
    (indices : List (Fin n))
    (H : Fin n → Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K)
    (U Ui : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K)
    (h : ∀ j ∈ indices, U * H j * Ui = H j) :
    U * (indices.map H).sum * Ui = (indices.map H).sum := by
  revert h
  induction indices with
  | nil =>
      intro h
      simp
  | cons j indices ih =>
      intro h
      have hj := h j (by simp)
      have hr : ∀ k ∈ indices, U * H k * Ui = H k := by
        intro k hk
        exact h k (by simp [hk])
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, hj, ih hr]

private theorem indexed_layer_logarithmic_derivative
    (L : FieldLayer (K := K) n dim q) (D : Derivation ℂ K K)
    (indices : List (Fin n)) (hn : indices.Nodup) :
    matrixDerivation D (gatePairProduct (indices.map L.gate)) *
        gatePairInverseProduct (indices.map L.gate) =
      (indices.map fun j => matrixDerivation D (L.gate j).1 * (L.gate j).2).sum := by
  revert hn
  induction indices with
  | nil =>
      intro hn
      simp [matrixDerivation_one]
  | cons i indices ih =>
      intro hn
      have hi : i ∉ indices := (List.nodup_cons.mp hn).1
      have hr : indices.Nodup := (List.nodup_cons.mp hn).2
      have hg : ∀ p ∈ indices.map L.gate, p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 := by
        intro p hp
        obtain ⟨j, _hj, rfl⟩ := List.mem_map.mp hp
        exact L.inverse_identities j
      have hprod := (gatePairProduct_mutual_inverse (indices.map L.gate) hg).1
      have hfixed : ∀ j ∈ indices,
          (L.gate i).1 * (matrixDerivation D (L.gate j).1 * (L.gate j).2) *
            (L.gate i).2 = matrixDerivation D (L.gate j).1 * (L.gate j).2 := by
        intro j hj
        have hji : j ≠ i := by
          intro hji
          subst j
          exact hi hj
        exact supportedSpan_pair_conjugate_disjoint (L.logarithmic_gate_mem D j)
          (L.gate_locality i) (L.layout.disjoint j i hji) (L.inverse_identities i).1
      simp only [List.map_cons, gatePairProduct_cons, gatePairInverseProduct_cons,
        List.sum_cons]
      rw [logarithmic_product_rule D (L.gate i).1 (gatePairProduct (indices.map L.gate))
        (L.gate i).2 (gatePairInverseProduct (indices.map L.gate)) hprod, ih hr]
      rw [conjugate_list_sum indices
        (fun j => matrixDerivation D (L.gate j).1 * (L.gate j).2)
        (L.gate i).1 (L.gate i).2 hfixed]

private theorem sum_ofFn_eq_fintype_sum {M : Type*} [AddCommMonoid M]
    {m : ℕ} (f : Fin m → M) : (List.ofFn f).sum = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ]
      exact congrArg (fun z => f 0 + z) (ih (fun i => f i.succ))

/-- The genuine layer derivative is the finite sum of local gate insertions. -/
theorem FieldLayer.logarithmic_derivative_eq_sum (L : FieldLayer (K := K) n dim q)
    (D : Derivation ℂ K K) :
    matrixDerivation D L.eval * L.evalInv =
      ∑ j : Fin n, matrixDerivation D (L.gate j).1 * (L.gate j).2 := by
  classical
  let indices : List (Fin n) := (List.ofFn fun j : Fin n => j).reverse
  have hn' : (List.ofFn fun j : Fin n => j).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hij
    have hij' := congrArg Fin.val hij
    simpa only [List.getElem_ofFn] using hij'
  have hn : indices.Nodup := by
    simpa only [indices, List.nodup_reverse] using hn'
  have hg : indices.map L.gate = (List.ofFn L.gate).reverse := by
    simp [indices, List.map_reverse, List.map_ofFn, Function.comp_def]
  have hs : (indices.map fun j => matrixDerivation D (L.gate j).1 * (L.gate j).2).sum =
      ∑ j : Fin n, matrixDerivation D (L.gate j).1 * (L.gate j).2 := by
    simp only [indices, List.map_reverse, List.sum_reverse, List.map_ofFn,
      Function.comp_def]
    exact sum_ofFn_eq_fintype_sum _
  have hh := indexed_layer_logarithmic_derivative L D indices hn
  rw [hg, hs] at hh
  exact hh

/-- An actual gate insertion, conjugated by all physically later layers. -/
def layerGateInsertionAt (D : Derivation ℂ K K) :
    (layers : List (FieldLayer (K := K) n dim q)) → Fin layers.length → Fin n →
      Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) K
  | [], i => Fin.elim0 i
  | L :: layers, i =>
      Fin.cases
        (fun j => fieldLayerSequenceEval layers *
          (matrixDerivation D (L.gate j).1 * (L.gate j).2) * fieldLayerSequenceInv layers)
        (fun r => layerGateInsertionAt D layers r) i

theorem layerGateInsertion_sum_cons (D : Derivation ℂ K K)
    (L : FieldLayer (K := K) n dim q) (layers : List (FieldLayer (K := K) n dim q)) :
    (∑ r : Fin (L :: layers).length, ∑ j : Fin n, layerGateInsertionAt D (L :: layers) r j) =
      fieldLayerSequenceEval layers *
          (∑ j : Fin n, matrixDerivation D (L.gate j).1 * (L.gate j).2) *
            fieldLayerSequenceInv layers +
        ∑ r : Fin layers.length, ∑ j : Fin n, layerGateInsertionAt D layers r j := by
  change (∑ r : Fin (layers.length + 1),
    ∑ j : Fin n, layerGateInsertionAt D (L :: layers) r j) = _
  rw [Fin.sum_univ_succ]
  simp only [layerGateInsertionAt, Fin.cases_zero, Fin.cases_succ,
    Finset.mul_sum, Finset.sum_mul]

/-- The total derivative expansion is derived from the actual field-valued layers. -/
theorem fieldLayerSequence_logarithmic_derivative_eq_sum
    (D : Derivation ℂ K K) (layers : List (FieldLayer (K := K) n dim q)) :
    matrixDerivation D (fieldLayerSequenceEval layers) * fieldLayerSequenceInv layers =
      ∑ r : Fin layers.length, ∑ j : Fin n, layerGateInsertionAt D layers r j := by
  induction layers with
  | nil =>
      simp [fieldLayerSequenceEval, fieldLayerSequenceInv, matrixDerivation_one]
  | cons L layers ih =>
      rw [fieldLayerSequenceEval, fieldLayerSequenceInv,
        logarithmic_product_rule D (fieldLayerSequenceEval layers) L.eval
          (fieldLayerSequenceInv layers) L.evalInv L.mutual_inverse.1,
        L.logarithmic_derivative_eq_sum D, ih, layerGateInsertion_sum_cons]
      exact add_comm _ _

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_FieldLayerDerivative
