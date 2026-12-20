module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Maps.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

set_option maxHeartbeats 3000000

/- Arithmetic -/
section Merged_Arithmetic
/-!
# Arithmetic dependencies for the critical-depth manuscript

The source manuscript is bound separately by its SHA-256 manifest. This module
proves only integer threshold, light-cone, and support-count arithmetic. It does
not define quantum codes or circuits and does not prove either main theorem.

For positive arity, `ceilDiv w q` is the usual ceiling of `w / q`. The explicit
zero case makes the iteration meaningful for an empty support as well.
-/

namespace CriticalDepth.Arithmetic

def ceilHalf (h : ℕ) : ℕ := (h + 1) / 2

def criticalDepth (q d : ℕ) : ℕ := 2 * Nat.clog q d - 1

/-- Bridge from the discrete ceiling logarithm to the manuscript's real formula. -/
theorem clog_eq_natCeil_log (q d : ℕ) :
    Nat.clog q d = ⌈Real.log (d : ℝ) / Real.log (q : ℝ)⌉₊ := by
  simpa only [Real.logb] using (Real.natCeil_logb_natCast q d).symm

theorem criticalDepth_eq_log (q d : ℕ) :
    criticalDepth q d = 2 * ⌈Real.log (d : ℝ) / Real.log (q : ℝ)⌉₊ - 1 := by
  unfold criticalDepth
  rw [clog_eq_natCeil_log]

/-- The strict depth threshold is exactly the strict two-sided cone bound. -/
theorem below_threshold_iff (q d h : ℕ) (hq : 2 ≤ q) :
    h < criticalDepth q d ↔ q ^ ceilHalf h < d := by
  have hq' : 1 < q := by omega
  change h < 2 * Nat.clog q d - 1 ↔ q ^ ((h + 1) / 2) < d
  rw [← Nat.lt_clog_iff_pow_lt hq']
  omega

theorem below_threshold_log_iff (q d h : ℕ) (hq : 2 ≤ q) :
    h < 2 * ⌈Real.log (d : ℝ) / Real.log (q : ℝ)⌉₊ - 1 ↔
      q ^ ceilHalf h < d := by
  rw [← criticalDepth_eq_log]
  exact below_threshold_iff q d h hq

/-- Unary gates satisfy the cone inequality at every finite depth, without `log₁`. -/
theorem unary_cone_bound (d h : ℕ) (hd : 2 ≤ d) :
    (1 : ℕ) ^ ceilHalf h < d := by
  simpa only [one_pow] using (show 1 < d by omega)

/-- One of the forward and backward layer counts is at most `ceil(h/2)`. -/
theorem layer_min_le_ceilHalf (h ℓ : ℕ) (_hℓ : 1 ≤ ℓ) (hℓh : ℓ ≤ h) :
    min ℓ (h - ℓ + 1) ≤ ceilHalf h := by
  unfold ceilHalf
  by_cases ha : ℓ ≤ (h + 1) / 2
  · exact (min_le_left _ _).trans ha
  · have hb : h - ℓ + 1 ≤ (h + 1) / 2 := by omega
    exact (min_le_right _ _).trans hb

def ceilDiv (w q : ℕ) : ℕ := if w = 0 then 0 else (w - 1) / q + 1

@[simp] theorem ceilDiv_zero (q : ℕ) : ceilDiv 0 q = 0 := by
  simp [ceilDiv]

@[simp] theorem ceilDiv_one (w : ℕ) : ceilDiv w 1 = w := by
  cases w <;> simp [ceilDiv]

theorem ceilDiv_of_pos {w : ℕ} (hw : 0 < w) (q : ℕ) :
    ceilDiv w q = (w - 1) / q + 1 := by
  simp [ceilDiv, Nat.ne_of_gt hw]

theorem ceilDiv_pos {w : ℕ} (hw : 0 < w) (q : ℕ) : 0 < ceilDiv w q := by
  rw [ceilDiv_of_pos hw]
  exact Nat.succ_pos _

/-- Ceiling divisions compose by multiplying their denominators. -/
theorem ceilDiv_comp (w a b : ℕ) :
    ceilDiv (ceilDiv w a) b = ceilDiv w (a * b) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : 0 < w := by omega
    rw [ceilDiv_of_pos (ceilDiv_pos hw' a), ceilDiv_of_pos hw',
      ceilDiv_of_pos hw']
    simp only [Nat.add_sub_cancel_right]
    rw [Nat.div_div_eq_div_mul]

/-- The characteristic inequality for ordinary ceiling division. -/
theorem ceilDiv_le_iff (w q m : ℕ) (hq : 0 < q) :
    ceilDiv w q ≤ m ↔ w ≤ m * q := by
  by_cases hw : w = 0
  · simp [hw]
  · have hw' : 0 < w := by omega
    rw [ceilDiv_of_pos hw']
    constructor
    · intro h
      have hd : (w - 1) / q < m := by omega
      have hm : w - 1 < m * q := (Nat.div_lt_iff_lt_mul hq).mp hd
      omega
    · intro h
      have hm : w - 1 < m * q := by omega
      have hd : (w - 1) / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hm
      omega

/-- The support count resulting from one ceiling-division compression per round. -/
def compressedWeight (q d : ℕ) : ℕ → ℕ
  | 0 => d
  | r + 1 => ceilDiv (compressedWeight q d r) q

theorem compressedWeight_eq_ceilDiv_pow (q d r : ℕ) :
    compressedWeight q d r = ceilDiv d (q ^ r) := by
  induction r with
  | zero => simp [compressedWeight]
  | succ r ih =>
      rw [compressedWeight, ih, ceilDiv_comp, pow_succ]

theorem compressedWeight_eq (q d r : ℕ) (hd : 0 < d) :
    compressedWeight q d r = (d - 1) / q ^ r + 1 := by
  rw [compressedWeight_eq_ceilDiv_pow, ceilDiv_of_pos hd]

theorem compressedWeight_pos (q d r : ℕ) (hd : 0 < d) :
    0 < compressedWeight q d r := by
  rw [compressedWeight_eq_ceilDiv_pow]
  exact ceilDiv_pos hd _

theorem compressedWeight_le_iff (q d r m : ℕ) (hq : 0 < q) :
    compressedWeight q d r ≤ m ↔ d ≤ m * q ^ r := by
  rw [compressedWeight_eq_ceilDiv_pow]
  exact ceilDiv_le_iff d (q ^ r) m (pow_pos hq r)

theorem clog_pos_of_two_le (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    0 < Nat.clog q d := by
  have hq' : 1 < q := by omega
  have hp : d ≤ q ^ Nat.clog q d :=
    (Nat.clog_le_iff_le_pow hq').mp (le_refl _)
  by_contra hn
  have hz : Nat.clog q d = 0 := by omega
  rw [hz] at hp
  simp only [pow_zero] at hp
  omega

theorem clog_eq_one_of_distance_le_arity (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hdq : d ≤ q) : Nat.clog q d = 1 := by
  have hm : 0 < Nat.clog q d := clog_pos_of_two_le q d hq hd
  have hu : Nat.clog q d ≤ 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < q)).mpr
    (by simpa only [pow_one] using hdq)
  omega

/-- `ceil(log_q d)-1` compression rounds leave at most `q` active sites. -/
theorem compressedWeight_at_clog_pred_le (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    compressedWeight q d (Nat.clog q d - 1) ≤ q := by
  have hq' : 1 < q := by omega
  have hp : d ≤ q ^ Nat.clog q d :=
    (Nat.clog_le_iff_le_pow hq').mp (le_refl _)
  have hm : 0 < Nat.clog q d := clog_pos_of_two_le q d hq hd
  have hs : Nat.clog q d - 1 + 1 = Nat.clog q d := by omega
  have hp' : d ≤ q ^ (Nat.clog q d - 1 + 1) := by
    rw [hs]
    exact hp
  rw [pow_succ] at hp'
  apply (compressedWeight_le_iff q d (Nat.clog q d - 1) q (by omega)).mpr
  simpa only [Nat.mul_comm] using hp'

/-- Compression, one rotation layer, and uncomputation give the stated count. -/
theorem synthesis_depth_count (m : ℕ) (hm : 0 < m) :
    (m - 1) + 1 + (m - 1) = 2 * m - 1 := by
  omega

theorem synthesis_depth_at_clog (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    (Nat.clog q d - 1) + 1 + (Nat.clog q d - 1) = criticalDepth q d := by
  unfold criticalDepth
  exact synthesis_depth_count _ (clog_pos_of_two_le q d hq hd)

end CriticalDepth.Arithmetic
end Merged_Arithmetic

/- ComponentConstants -/
section Merged_ComponentConstants
/-!
# Integrality from scalar values on prime components

If an element agrees with a base scalar modulo every minimal prime of a
Noetherian algebra, a product of the corresponding linear polynomials has
nilpotent value at that element. A power of that monic polynomial is an
annihilating polynomial. Nilpotents in the coordinate algebra are therefore
allowed; no reducedness assumption is imposed.
-/

namespace CriticalDepth

open Polynomial

universe u v

/-- Scalar values modulo the finitely many minimal prime components give
an integral element. The scalar witness may depend on the component. -/
theorem isIntegral_of_scalar_mod_minimalPrimes
    (F : Type u) (R : Type v)
    [Field F] [CommRing R] [Algebra F R] [IsNoetherianRing R]
    (r : R)
    (h : ∀ p ∈ (⊥ : Ideal R).minimalPrimes,
      ∃ c : F, r - algebraMap F R c ∈ p) :
    IsIntegral F r := by
  classical
  let primes := (⊥ : Ideal R).minimalPrimes
  have hfinite : primes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R (⊥ : Ideal R)
  let ps : Finset (Ideal R) := hfinite.toFinset
  let c : Ideal R → F := fun p =>
    if hp : p ∈ primes then Classical.choose (h p hp) else 0
  have hc (p : Ideal R) (hp : p ∈ primes) :
      r - algebraMap F R (c p) ∈ p := by
    simpa only [c, dif_pos hp] using Classical.choose_spec (h p hp)
  let P : F[X] := ∏ p ∈ ps, (X - C (c p))
  have hmonic_aux (s : Finset (Ideal R)) :
      (∏ p ∈ s, (X - C (c p)) : F[X]).Monic := by
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        exact (monic_X_sub_C (c p)).mul ih
  have hmonic : P.Monic := hmonic_aux ps
  have hmem (p : Ideal R) (hp : p ∈ primes) : aeval r P ∈ p := by
    have hp_ps : p ∈ ps := by simpa [ps] using hp
    have hprod (s : Finset (Ideal R)) :
        p ∈ s → (∏ q ∈ s, (r - algebraMap F R (c q))) ∈ p := by
      induction s using Finset.induction with
      | empty => intro hps; simp at hps
      | @insert q s hqs ih =>
          intro hps
          rw [Finset.prod_insert hqs]
          rcases Finset.mem_insert.mp hps with hpq | hps
          · subst q
            exact p.mul_mem_right _ (hc p hp)
          · exact p.mul_mem_left _ (ih hps)
    simpa only [P, map_prod, map_sub, aeval_X, aeval_C] using hprod ps hp_ps
  have hrad : aeval r P ∈ (⊥ : Ideal R).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.mpr hmem
  change ∃ N : ℕ, (aeval r P) ^ N ∈ (⊥ : Ideal R) at hrad
  obtain ⟨N, hN⟩ := hrad
  have hzero : (aeval r P) ^ N = 0 := by simpa using hN
  refine ⟨P ^ N, hmonic.pow N, ?_⟩
  change aeval r (P ^ N) = 0
  rw [map_pow]
  exact hzero

end CriticalDepth
end Merged_ComponentConstants

/- DerivationExtension -/
section Merged_DerivationExtension
/-!
# Extending derivations through a formally etale algebra

The extension below is obtained from the universal property of Kahler
differentials and the base-change equivalence for a formally etale map.
It is an algebraic ingredient of the proposed proof of finiteness of the
logical image; this module does not assert either manuscript theorem.
-/

namespace CriticalDepth

universe u v w

variable (R : Type u) (S : Type v) (T : Type w)
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T]
variable [IsScalarTower R S T] [Algebra.FormallyEtale S T]

/-- Extend an `R`-derivation from `S` to `T` through a formally etale map.
The codomain is already `T`, so the tensor base change can be evaluated
directly in that codomain. -/
noncomputable def extendDerivationFormallyEtale
    (d : Derivation R S T) : Derivation R T T :=
  ((d.liftKaehlerDifferential.liftBaseChange T).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap).compDer
      (KaehlerDifferential.D R T)

/-- The extended derivation agrees with the given derivation on scalars
coming from `S`. -/
theorem extendDerivationFormallyEtale_algebraMap
    (d : Derivation R S T) (s : S) :
    extendDerivationFormallyEtale R S T d (algebraMap S T s) = d s := by
  change (d.liftKaehlerDifferential.liftBaseChange T)
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm
        (KaehlerDifferential.D R T (algebraMap S T s))) = d s
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp

section PolynomialCoordinates

variable (σ : Type v)
variable [Algebra (MvPolynomial σ R) T]
variable [IsScalarTower R (MvPolynomial σ R) T]
variable [Algebra.FormallyEtale (MvPolynomial σ R) T]

/-- The partial derivation in one polynomial coordinate, extended through
a formally etale algebra. No finiteness assumption on the variable type
is needed. -/
noncomputable def polynomialCoordinateDerivation
    (i : σ) : Derivation R T T :=
  extendDerivationFormallyEtale R (MvPolynomial σ R) T
    ((Algebra.linearMap (MvPolynomial σ R) T).compDer (MvPolynomial.pderiv i))

/-- The extended partial derivation sends its chosen coordinate to one. -/
theorem polynomialCoordinateDerivation_X (i : σ) :
    polynomialCoordinateDerivation R T σ i
      (algebraMap (MvPolynomial σ R) T (MvPolynomial.X i)) = 1 := by
  rw [polynomialCoordinateDerivation,
    extendDerivationFormallyEtale_algebraMap]
  change algebraMap (MvPolynomial σ R) T
      (MvPolynomial.pderiv i (MvPolynomial.X i)) = 1
  rw [MvPolynomial.pderiv_X_self, map_one]

/-- A polynomial coordinate cannot be annihilated by every base-linear
derivation after a formally etale extension to a nontrivial ring. -/
theorem not_all_derivations_vanish_on_polynomial_coordinate
    [Nontrivial T] (i : σ) :
    ¬ ∀ d : Derivation R T T,
      d (algebraMap (MvPolynomial σ R) T (MvPolynomial.X i)) = 0 := by
  intro h
  have hz := h (polynomialCoordinateDerivation R T σ i)
  rw [polynomialCoordinateDerivation_X] at hz
  exact one_ne_zero hz

end PolynomialCoordinates

section PolynomialPresentations

variable (σ : Type v)

/-- Transport a polynomial partial derivation through an algebra
equivalence, with values in the target algebra. -/
noncomputable def polynomialCoordinateDerivationOnAlgebra
    (e : MvPolynomial σ R ≃ₐ[R] S) (i : σ) : Derivation R S T :=
  Derivation.mk'
    (((Algebra.linearMap S T).restrictScalars R).comp
      (e.toLinearMap.comp
        ((MvPolynomial.pderiv i).toLinearMap.comp e.symm.toLinearMap)))
    (by
      intro a b
      change algebraMap S T (e (MvPolynomial.pderiv i (e.symm (a * b)))) =
        a • algebraMap S T (e (MvPolynomial.pderiv i (e.symm b))) +
        b • algebraMap S T (e (MvPolynomial.pderiv i (e.symm a)))
      rw [map_mul, (MvPolynomial.pderiv i).leibniz]
      simp [Algebra.smul_def])

theorem polynomialCoordinateDerivationOnAlgebra_X
    (e : MvPolynomial σ R ≃ₐ[R] S) (i : σ) :
    polynomialCoordinateDerivationOnAlgebra R S T σ e i
      (e (MvPolynomial.X i)) = 1 := by
  change algebraMap S T
      (e (MvPolynomial.pderiv i (e.symm (e (MvPolynomial.X i))))) = 1
  simp

/-- Extend a transported polynomial coordinate derivation through the
formally etale map from the presented algebra to its target. -/
noncomputable def polynomialCoordinateDerivationViaEquiv
    (e : MvPolynomial σ R ≃ₐ[R] S) (i : σ) : Derivation R T T :=
  extendDerivationFormallyEtale R S T
    (polynomialCoordinateDerivationOnAlgebra R S T σ e i)

theorem polynomialCoordinateDerivationViaEquiv_X
    (e : MvPolynomial σ R ≃ₐ[R] S) (i : σ) :
    polynomialCoordinateDerivationViaEquiv R S T σ e i
      (algebraMap S T (e (MvPolynomial.X i))) = 1 := by
  rw [polynomialCoordinateDerivationViaEquiv,
    extendDerivationFormallyEtale_algebraMap,
    polynomialCoordinateDerivationOnAlgebra_X]

end PolynomialPresentations

end CriticalDepth
end Merged_DerivationExtension

/- IntegralImage -/
section Merged_IntegralImage
/-!
Integral coordinates have a finite evaluation image over a field. This is a
finishing lemma for the proposed algebraic proof of manuscript Theorem 1.
Integrality of the actual circuit coordinates remains a separate obligation;
the lemma does not assume or assert the manuscript's finite-image conclusion.
-/

noncomputable section

namespace CriticalDepth

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

theorem integral_evaluation_range_finite (r : R) (hr : IsIntegral F r) :
    (Set.range fun f : R →ₐ[F] F => f r).Finite := by
  obtain ⟨p, hp, hpr⟩ := hr
  apply (Polynomial.finite_setOfPred_isRoot hp.ne_zero).subset
  rintro z ⟨f, rfl⟩
  change Polynomial.aeval (f r) p = 0
  rw [Polynomial.aeval_algHom_apply]
  change f (Polynomial.eval₂ (algebraMap F R) r p) = 0
  rw [hpr, map_zero]

theorem integral_coordinate_evaluation_image_finite {ι : Type*} [Fintype ι]
    (r : ι → R) (hr : ∀ i, IsIntegral F (r i)) :
    (Set.range fun f : R →ₐ[F] F => fun i => f (r i)).Finite := by
  classical
  let S : ι → Set F := fun i => Set.range fun f : R →ₐ[F] F => f (r i)
  have hS : ∀ i, (S i).Finite := fun i => integral_evaluation_range_finite (r i) (hr i)
  letI (i : ι) : Fintype (S i) := (hS i).fintype
  have hfinite : (Set.range fun v : (i : ι) → S i => fun i => (v i).1).Finite :=
    Set.finite_range _
  apply hfinite.subset
  rintro v ⟨f, rfl⟩
  exact ⟨fun i => ⟨f (r i), ⟨f, rfl⟩⟩, rfl⟩

end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_IntegralImage

/- MatrixCore -/
section Merged_MatrixCore
/-!
Concrete matrix conventions shared by the critical-depth development.

`ProjectivelyEquivalent` removes exactly one global unit-modulus complex
scalar. `IsScalar` does not allow different phases on separate sectors.
-/

namespace CriticalDepth

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Operator (ι : Type*) := Matrix ι ι ℂ

def IsScalar (A : Operator ι) : Prop :=
  ∃ z : ℂ, A = z • (1 : Operator ι)

def ProjectivelyEquivalent (A B : Operator ι) : Prop :=
  ∃ z : ℂ, star z * z = 1 ∧ A = z • B

/-- Both inverse equations are recorded, with the adjoint on the left first. -/
def IsUnitary (A : Operator ι) : Prop :=
  star A * A = 1 ∧ A * star A = 1

def affine (P : Operator ι) (a b : ℂ) : Operator ι :=
  a • (1 : Operator ι) + b • P

theorem projectivelyEquivalent_refl (A : Operator ι) :
    ProjectivelyEquivalent A A := by
  exact ⟨1, by simp, by simp⟩

theorem projectivelyEquivalent_symm {A B : Operator ι}
    (h : ProjectivelyEquivalent A B) : ProjectivelyEquivalent B A := by
  obtain ⟨z, hz, hAB⟩ := h
  refine ⟨star z, ?_, ?_⟩
  · simpa [mul_comm] using hz
  · calc
      B = (star z * z) • B := by rw [hz]; simp
      _ = star z • (z • B) := by rw [smul_smul]
      _ = star z • A := by rw [hAB]

theorem projectivelyEquivalent_trans {A B C : Operator ι}
    (hAB : ProjectivelyEquivalent A B) (hBC : ProjectivelyEquivalent B C) :
    ProjectivelyEquivalent A C := by
  obtain ⟨z, hz, hAB⟩ := hAB
  obtain ⟨w, hw, hBC⟩ := hBC
  refine ⟨z * w, ?_, ?_⟩
  · calc
      star (z * w) * (z * w) = (star z * z) * (star w * w) := by
        rw [star_mul]
        ring
      _ = 1 := by rw [hz, hw]; simp
  · rw [hAB, hBC, smul_smul]

def projectiveSetoid (ι : Type*) [Fintype ι] [DecidableEq ι] : Setoid (Operator ι) where
  r := ProjectivelyEquivalent
  iseqv := ⟨projectivelyEquivalent_refl, projectivelyEquivalent_symm,
    projectivelyEquivalent_trans⟩

abbrev ProjectiveOperator (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Quotient (projectiveSetoid ι)

def projectiveClass (A : Operator ι) : ProjectiveOperator ι :=
  Quotient.mk (projectiveSetoid ι) A

theorem projectivelyEquivalent_one_isScalar {A : Operator ι}
    (h : ProjectivelyEquivalent A 1) : IsScalar A := by
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

theorem isScalar_of_smul {P : Operator ι} {z : ℂ} (hz : z ≠ 0)
    (h : IsScalar (z • P)) : IsScalar P := by
  obtain ⟨a, ha⟩ := h
  refine ⟨z⁻¹ * a, ?_⟩
  calc
    P = z⁻¹ • (z • P) := by simp [smul_smul, hz]
    _ = z⁻¹ • (a • (1 : Operator ι)) := by rw [ha]
    _ = (z⁻¹ * a) • (1 : Operator ι) := by rw [smul_smul]

/-- A nonscalar matrix and the identity are linearly independent. -/
theorem affine_eq_zero_coefficients {P : Operator ι} (hP : ¬ IsScalar P)
    {a b : ℂ} (h : affine P a b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply hP
    have hbp : b • P = -(a • (1 : Operator ι)) := by
      have hh := congrArg (fun X : Operator ι => X - a • (1 : Operator ι)) h
      simpa [affine, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hh
    refine ⟨-(b⁻¹ * a), ?_⟩
    calc
      P = b⁻¹ • (b • P) := by simp [smul_smul, hb]
      _ = b⁻¹ • (-(a • (1 : Operator ι))) := by rw [hbp]
      _ = (-(b⁻¹ * a)) • (1 : Operator ι) := by simp [smul_smul]
  subst b
  constructor
  · by_contra ha
    have hone : (1 : Operator ι) = 0 := by
      have hh := congrArg (fun X : Operator ι => a⁻¹ • X) h
      simpa [affine, smul_smul, ha] using hh
    apply hP
    refine ⟨0, ?_⟩
    have hzero : P = 0 := by
      calc
        P = P * 1 := by simp
        _ = P * 0 := by rw [hone]
        _ = 0 := by simp
    simpa using hzero
  · rfl

theorem affine_coefficients_unique {P : Operator ι} (hP : ¬ IsScalar P)
    {a b c d : ℂ} (h : affine P a b = affine P c d) : a = c ∧ b = d := by
  have hzero : affine P (a - c) (b - d) = 0 := by
    calc
      affine P (a - c) (b - d) = affine P a b - affine P c d := by
        simp only [affine, sub_smul]
        abel
      _ = 0 := sub_eq_zero.mpr h
  obtain ⟨ha, hb⟩ := affine_eq_zero_coefficients hP hzero
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

theorem affine_mul {P : Operator ι} (hP : P * P = 1)
    (a b c d : ℂ) :
    affine P a b * affine P c d = affine P (a * c + b * d) (a * d + b * c) := by
  simp only [affine, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, mul_one, one_mul, hP, add_smul]
  simp only [mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
  abel

theorem star_affine {P : Operator ι} (hP : star P = P) (a b : ℂ) :
    star (affine P a b) = affine P (star a) (star b) := by
  simp [affine, hP]

end CriticalDepth
end Merged_MatrixCore

/- MatrixDerivation -/
section Merged_MatrixDerivation
/-!
Entrywise relative derivations and the algebraic gate-insertion product rule.
No differentiability or conjugation on an extension field is assumed here.
This supplies algebraic identities for the proposed alternative proof route;
the circuit-coordinate application remains a separate proof obligation.
-/

namespace CriticalDepth

open Matrix
open scoped BigOperators

variable {F A ι κ μ : Type*} [Field F] [CommRing A] [Algebra F A]

def matrixDerivation (D : Derivation F A A) (M : Matrix ι κ A) : Matrix ι κ A :=
  fun i j => D (M i j)

theorem matrixDerivation_zero (D : Derivation F A A) :
    matrixDerivation D (0 : Matrix ι κ A) = 0 := by
  ext i j
  simp [matrixDerivation]

theorem matrixDerivation_add (D : Derivation F A A) (M N : Matrix ι κ A) :
    matrixDerivation D (M + N) = matrixDerivation D M + matrixDerivation D N := by
  ext i j
  simp [matrixDerivation]

theorem matrixDerivation_constant (D : Derivation F A A) (M : Matrix ι κ F) :
    matrixDerivation D (M.map (algebraMap F A)) = 0 := by
  ext i j
  exact D.map_algebraMap (M i j)

theorem matrixDerivation_one [DecidableEq ι] (D : Derivation F A A) :
    matrixDerivation D (1 : Matrix ι ι A) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [matrixDerivation, Matrix.one_apply, h]

theorem matrixDerivation_mul [Fintype κ] (D : Derivation F A A)
    (M : Matrix ι κ A) (N : Matrix κ μ A) :
    matrixDerivation D (M * N) =
      matrixDerivation D M * N + M * matrixDerivation D N := by
  ext i j
  simp [matrixDerivation, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib, mul_comm, add_comm]

theorem matrixDerivation_inverse [Fintype ι] [DecidableEq ι]
    (D : Derivation F A A) (U Uinv : Matrix ι ι A)
    (hU : U * Uinv = 1) (hinv : Uinv * U = 1) :
    matrixDerivation D Uinv = -(Uinv * matrixDerivation D U * Uinv) := by
  have hd : matrixDerivation D U * Uinv + U * matrixDerivation D Uinv = 0 := by
    rw [← matrixDerivation_mul, hU, matrixDerivation_one]
  have hleft := congrArg (fun M : Matrix ι ι A => Uinv * M) hd
  simp only [mul_add, mul_zero, ← mul_assoc, hinv, one_mul] at hleft
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [add_comm] using hleft

/-- Two-factor logarithmic derivative identity, with inverse variables explicit. -/
theorem logarithmic_product_rule [Fintype ι] [DecidableEq ι]
    (D : Derivation F A A) (U V Uinv Vinv : Matrix ι ι A)
    (hV : V * Vinv = 1) :
    matrixDerivation D (U * V) * (Vinv * Uinv) =
      matrixDerivation D U * Uinv +
        U * (matrixDerivation D V * Vinv) * Uinv := by
  rw [matrixDerivation_mul]
  calc
    (matrixDerivation D U * V + U * matrixDerivation D V) * (Vinv * Uinv) =
        matrixDerivation D U * (V * Vinv) * Uinv +
          U * (matrixDerivation D V * Vinv) * Uinv := by noncomm_ring
    _ = _ := by rw [hV]; simp

end CriticalDepth
end Merged_MatrixDerivation

/- AlgebraicFrame -/
section Merged_AlgebraicFrame
/-!
# Algebraic frame transfer and finite gate insertions

Inverse matrices are explicit variables. The frame identities themselves do
not require the encoding matrices to be constant under a derivation; the
subsequent circuit application may impose that additional property.

The insertion theorem uses an actual finite sum over the list's gate indices.
The list product is taken in its written matrix order; physical execution
order is obtained by supplying the corresponding reversed gate list.
-/

namespace CriticalDepth

open Matrix
open scoped Kronecker BigOperators

variable {F K Phys Code Log Gauge : Type*}
variable [Field F] [Field K] [Algebra F K]
variable [Fintype Phys] [DecidableEq Phys]
variable [Fintype Code] [DecidableEq Code]
variable [Fintype Log] [DecidableEq Log]
variable [Fintype Gauge] [DecidableEq Gauge]

theorem algebraic_forward_of_backward_frame
    (E : Matrix Code Phys K) (V : Matrix Phys Code K)
    (U Ui H : Matrix Phys Phys K) (T Ti : Matrix Code Code K)
    (hUUi : U * Ui = 1) (_hUiU : Ui * U = 1)
    (hTTi : T * Ti = 1) (_hTiT : Ti * T = 1)
    (hencoded : U * V = V * T) (hdual : E * U = T * E) :
    E * H * V = T * (E * Ui * H * U * V) * Ti := by
  have hleft : T * E * Ui = E := by
    calc
      T * E * Ui = (E * U) * Ui := by rw [← hdual]
      _ = E := by rw [Matrix.mul_assoc, hUUi, Matrix.mul_one]
  have hright : U * V * Ti = V := by
    rw [hencoded, Matrix.mul_assoc, hTTi, Matrix.mul_one]
  calc
    E * H * V = (T * E * Ui) * H * (U * V * Ti) := by rw [hleft, hright]
    _ = T * (E * Ui * H * U * V) * Ti := by simp only [Matrix.mul_assoc]

theorem algebraic_gauge_kronecker_conjugation
    (W Wi : Matrix Log Log K) (Z Zi N : Matrix Gauge Gauge K)
    (hWWi : W * Wi = 1) :
    (W ⊗ₖ Z) * ((1 : Matrix Log Log K) ⊗ₖ N) * (Wi ⊗ₖ Zi) =
      (1 : Matrix Log Log K) ⊗ₖ (Z * N * Zi) := by
  calc
    (W ⊗ₖ Z) * ((1 : Matrix Log Log K) ⊗ₖ N) * (Wi ⊗ₖ Zi) =
        ((W * 1) ⊗ₖ (Z * N)) * (Wi ⊗ₖ Zi) := by
          rw [← Matrix.mul_kronecker_mul W (1 : Matrix Log Log K) Z N]
    _ = ((W * 1) * Wi) ⊗ₖ ((Z * N) * Zi) :=
      (Matrix.mul_kronecker_mul (W * 1) Wi (Z * N) Zi).symm
    _ = (1 : Matrix Log Log K) ⊗ₖ (Z * N * Zi) := by rw [mul_one, hWWi]

theorem algebraic_gauge_frame_transfer
    (E : Matrix (Log × Gauge) Phys K) (V : Matrix Phys (Log × Gauge) K)
    (U Ui H : Matrix Phys Phys K) (W Wi : Matrix Log Log K)
    (Z Zi N : Matrix Gauge Gauge K)
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (hWWi : W * Wi = 1) (hWiW : Wi * W = 1)
    (hZZi : Z * Zi = 1) (hZiZ : Zi * Z = 1)
    (hencoded : U * V = V * (W ⊗ₖ Z))
    (hdual : E * U = (W ⊗ₖ Z) * E)
    (hbackward : E * Ui * H * U * V = (1 : Matrix Log Log K) ⊗ₖ N) :
    E * H * V = (1 : Matrix Log Log K) ⊗ₖ (Z * N * Zi) := by
  have hTTi : (W ⊗ₖ Z) * (Wi ⊗ₖ Zi) = 1 := by
    rw [← Matrix.mul_kronecker_mul W Wi Z Zi, hWWi, hZZi,
      Matrix.one_kronecker_one]
  have hTiT : (Wi ⊗ₖ Zi) * (W ⊗ₖ Z) = 1 := by
    rw [← Matrix.mul_kronecker_mul Wi W Zi Z, hWiW, hZiZ,
      Matrix.one_kronecker_one]
  calc
    E * H * V = (W ⊗ₖ Z) * (E * Ui * H * U * V) * (Wi ⊗ₖ Zi) :=
      algebraic_forward_of_backward_frame E V U Ui H (W ⊗ₖ Z) (Wi ⊗ₖ Zi)
        hUUi hUiU hTTi hTiT hencoded hdual
    _ = (W ⊗ₖ Z) * ((1 : Matrix Log Log K) ⊗ₖ N) * (Wi ⊗ₖ Zi) := by
      rw [hbackward]
    _ = (1 : Matrix Log Log K) ⊗ₖ (Z * N * Zi) :=
      algebraic_gauge_kronecker_conjugation W Wi Z Zi N hWWi

section GateInsertions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev GateWithInverse (ι : Type*) (K : Type*) :=
  Matrix ι ι K × Matrix ι ι K

def gatePairProduct (gates : List (GateWithInverse ι K)) : Matrix ι ι K :=
  (gates.map Prod.fst).prod

def gatePairInverseProduct (gates : List (GateWithInverse ι K)) : Matrix ι ι K :=
  (gates.reverse.map Prod.snd).prod

@[simp] theorem gatePairProduct_nil : gatePairProduct ([] : List (GateWithInverse ι K)) = 1 := by
  simp [gatePairProduct]

@[simp] theorem gatePairInverseProduct_nil :
    gatePairInverseProduct ([] : List (GateWithInverse ι K)) = 1 := by
  simp [gatePairInverseProduct]

@[simp] theorem gatePairProduct_cons
    (p : GateWithInverse ι K) (gates : List (GateWithInverse ι K)) :
    gatePairProduct (p :: gates) = p.1 * gatePairProduct gates := by
  simp [gatePairProduct]

@[simp] theorem gatePairInverseProduct_cons
    (p : GateWithInverse ι K) (gates : List (GateWithInverse ι K)) :
    gatePairInverseProduct (p :: gates) = gatePairInverseProduct gates * p.2 := by
  simp [gatePairInverseProduct, List.reverse_cons, List.map_append, List.prod_append]

theorem gatePairProduct_mutual_inverse
    (gates : List (GateWithInverse ι K))
    (hgate : ∀ p ∈ gates, p.1 * p.2 = 1 ∧ p.2 * p.1 = 1) :
    gatePairProduct gates * gatePairInverseProduct gates = 1 ∧
      gatePairInverseProduct gates * gatePairProduct gates = 1 := by
  revert hgate
  induction gates with
  | nil =>
      intro hgate
      simp
  | cons p gates ih =>
      intro hgate
      have hp := hgate p (by simp)
      have hg : ∀ q ∈ gates, q.1 * q.2 = 1 ∧ q.2 * q.1 = 1 := by
        intro q hq
        exact hgate q (by simp [hq])
      obtain ⟨hprod, hinv⟩ := ih hg
      simp only [gatePairProduct_cons, gatePairInverseProduct_cons]
      constructor
      · calc
          (p.1 * gatePairProduct gates) * (gatePairInverseProduct gates * p.2) =
              p.1 * (gatePairProduct gates * gatePairInverseProduct gates) * p.2 := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hprod, mul_one, hp.1]
      · calc
          (gatePairInverseProduct gates * p.2) * (p.1 * gatePairProduct gates) =
              gatePairInverseProduct gates * (p.2 * p.1) * gatePairProduct gates := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hp.2, mul_one, hinv]

/-- A particular actual conjugated insertion, indexed by the finite gate list. -/
def gateInsertionAt (D : Derivation F K K) :
    (gates : List (GateWithInverse ι K)) → Fin gates.length → Matrix ι ι K
  | [], i => Fin.elim0 i
  | p :: gates, i =>
    Fin.cases (matrixDerivation D p.1 * p.2)
      (fun j => p.1 * gateInsertionAt D gates j * p.2) i

theorem gateInsertion_sum_cons
    (D : Derivation F K K) (p : GateWithInverse ι K)
    (gates : List (GateWithInverse ι K)) :
    (∑ i : Fin (p :: gates).length, gateInsertionAt D (p :: gates) i) =
      matrixDerivation D p.1 * p.2 +
        p.1 * (∑ i : Fin gates.length, gateInsertionAt D gates i) * p.2 := by
  change (∑ i : Fin (gates.length + 1), gateInsertionAt D (p :: gates) i) = _
  rw [Fin.sum_univ_succ]
  simp only [gateInsertionAt, Fin.cases_zero, Fin.cases_succ,
    Finset.mul_sum, Finset.sum_mul]

/-- The genuine finite gate-insertion expansion, with no assumed generator identity. -/
theorem logarithmic_gateProduct_insertion_sum
    (D : Derivation F K K) (gates : List (GateWithInverse ι K))
    (hgate : ∀ p ∈ gates, p.1 * p.2 = 1 ∧ p.2 * p.1 = 1) :
    matrixDerivation D (gatePairProduct gates) * gatePairInverseProduct gates =
      ∑ i : Fin gates.length, gateInsertionAt D gates i := by
  revert hgate
  induction gates with
  | nil =>
      intro hgate
      simp [matrixDerivation_one]
  | cons p gates ih =>
      intro hgate
      have hg : ∀ q ∈ gates, q.1 * q.2 = 1 ∧ q.2 * q.1 = 1 := by
        intro q hq
        exact hgate q (by simp [hq])
      have hprod := (gatePairProduct_mutual_inverse gates hg).1
      rw [gatePairProduct_cons, gatePairInverseProduct_cons,
        logarithmic_product_rule D p.1 (gatePairProduct gates) p.2
          (gatePairInverseProduct gates) hprod,
        gateInsertion_sum_cons]
      rw [ih hg]

end GateInsertions
end CriticalDepth
end Merged_AlgebraicFrame

/- AlgebraicRigidity -/
section Merged_AlgebraicRigidity
/-!
# Algebraic infinitesimal rigidity of an encoded factorization

All matrices in this module have entries in the extension field `K`.
Inverse matrices and the encoding dual are explicit algebraic variables;
there is no conjugation operation on `K` and no implicit Hermitian premise.
The circuit-support and distance argument producing gauge-only compression
is a separate obligation.
-/

namespace CriticalDepth

open Matrix
open scoped Kronecker

variable {F K Phys Log Gauge : Type*}
variable [Field F] [Field K] [Algebra F K]
variable [Fintype Phys] [DecidableEq Phys]
variable [Fintype Log] [DecidableEq Log]
variable [Fintype Gauge] [DecidableEq Gauge]

theorem matrixDerivation_kronecker (D : Derivation F K K)
    (A : Matrix Log Log K) (B : Matrix Gauge Gauge K) :
    matrixDerivation D (A ⊗ₖ B) =
      matrixDerivation D A ⊗ₖ B + A ⊗ₖ matrixDerivation D B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [matrixDerivation, Matrix.kronecker_apply, Derivation.leibniz,
    smul_eq_mul, mul_comm, add_comm]

/-- One gauge diagonal block forces the logical generator to be scalar. -/
theorem scalarity_of_tensor_generator_overField [Nonempty Gauge]
    (A : Matrix Log Log K) (B M : Matrix Gauge Gauge K)
    (h : A ⊗ₖ (1 : Matrix Gauge Gauge K) + (1 : Matrix Log Log K) ⊗ₖ B =
      (1 : Matrix Log Log K) ⊗ₖ M) :
    ∃ scalar : K, A = scalar • (1 : Matrix Log Log K) := by
  classical
  let j : Gauge := Classical.choice inferInstance
  refine ⟨M j j - B j j, ?_⟩
  ext i k
  have hh := congrArg (fun X : Matrix (Log × Gauge) (Log × Gauge) K => X (i, j) (k, j)) h
  by_cases hik : i = k
  · subst k
    simp [Matrix.kronecker_apply] at hh ⊢
    linear_combination hh
  · simpa [Matrix.kronecker_apply, Matrix.one_apply, hik] using hh

/-- The encoded logarithmic derivative splits into logical and gauge terms. -/
theorem encoded_logarithmic_generator
    (D : Derivation F K K)
    (E : Matrix (Log × Gauge) Phys K) (V : Matrix Phys (Log × Gauge) K)
    (U Ui : Matrix Phys Phys K) (W Wi : Matrix Log Log K)
    (Z Zi : Matrix Gauge Gauge K)
    (hEV : E * V = 1)
    (_hE : matrixDerivation D E = 0) (hV : matrixDerivation D V = 0)
    (_hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (hWWi : W * Wi = 1) (_hWiW : Wi * W = 1)
    (hZZi : Z * Zi = 1) (_hZiZ : Zi * Z = 1)
    (hencoded : U * V = V * (W ⊗ₖ Z))
    (_hdual : E * U = (W ⊗ₖ Z) * E) :
    E * (matrixDerivation D U * Ui) * V =
      (matrixDerivation D W * Wi) ⊗ₖ (1 : Matrix Gauge Gauge K) +
        (1 : Matrix Log Log K) ⊗ₖ (matrixDerivation D Z * Zi) := by
  have hTTi : (W ⊗ₖ Z) * (Wi ⊗ₖ Zi) = 1 := by
    rw [← Matrix.mul_kronecker_mul W Wi Z Zi, hWWi, hZZi,
      Matrix.one_kronecker_one]
  have hUiV : Ui * V = V * (Wi ⊗ₖ Zi) := by
    calc
      Ui * V = (Ui * V) * ((W ⊗ₖ Z) * (Wi ⊗ₖ Zi)) := by rw [hTTi]; simp
      _ = Ui * (V * (W ⊗ₖ Z)) * (Wi ⊗ₖ Zi) := by simp only [Matrix.mul_assoc]
      _ = Ui * (U * V) * (Wi ⊗ₖ Zi) := by rw [← hencoded]
      _ = V * (Wi ⊗ₖ Zi) := by simp only [← Matrix.mul_assoc, hUiU, Matrix.one_mul]
  have hdUV : matrixDerivation D U * V = V * matrixDerivation D (W ⊗ₖ Z) := by
    have hh := congrArg (matrixDerivation D) hencoded
    simpa only [matrixDerivation_mul, hV, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add] using hh
  calc
    E * (matrixDerivation D U * Ui) * V = E * (matrixDerivation D U * (Ui * V)) := by
      simp only [Matrix.mul_assoc]
    _ = E * (matrixDerivation D U * (V * (Wi ⊗ₖ Zi))) := by rw [hUiV]
    _ = E * (matrixDerivation D U * V) * (Wi ⊗ₖ Zi) := by
      simp only [Matrix.mul_assoc]
    _ = E * (V * matrixDerivation D (W ⊗ₖ Z)) * (Wi ⊗ₖ Zi) := by rw [hdUV]
    _ = matrixDerivation D (W ⊗ₖ Z) * (Wi ⊗ₖ Zi) := by
      simp only [← Matrix.mul_assoc, hEV, one_mul]
    _ = (matrixDerivation D W * Wi) ⊗ₖ (1 : Matrix Gauge Gauge K) +
        (1 : Matrix Log Log K) ⊗ₖ (matrixDerivation D Z * Zi) := by
      rw [matrixDerivation_kronecker, add_mul,
        ← Matrix.mul_kronecker_mul (matrixDerivation D W) Wi Z Zi,
        ← Matrix.mul_kronecker_mul W Wi (matrixDerivation D Z) Zi,
        hWWi, hZZi]

theorem matrixDerivation_of_scalar_logarithmic_derivative
    (D : Derivation F K K) (W Wi : Matrix Log Log K) (scalar : K)
    (hWiW : Wi * W = 1)
    (hscalar : matrixDerivation D W * Wi = scalar • (1 : Matrix Log Log K)) :
    matrixDerivation D W = scalar • W := by
  calc
    matrixDerivation D W = (matrixDerivation D W * Wi) * W := by
      simp only [Matrix.mul_assoc, hWiW, mul_one]
    _ = (scalar • (1 : Matrix Log Log K)) * W := by rw [hscalar]
    _ = scalar • W := by simp [smul_mul_assoc]

theorem matrixDerivation_inverse_of_scalar_derivative
    (D : Derivation F K K) (W Wi : Matrix Log Log K) (scalar : K)
    (hWWi : W * Wi = 1) (hWiW : Wi * W = 1)
    (hscalar : matrixDerivation D W = scalar • W) :
    matrixDerivation D Wi = -(scalar • Wi) := by
  rw [matrixDerivation_inverse D W Wi hWWi hWiW, hscalar]
  simp only [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, hWiW, one_mul]

theorem projective_coordinates_derivation_zero_of_scalar_derivatives
    (D : Derivation F K K) (W Wi : Matrix Log Log K) (scalar : K)
    (hW : matrixDerivation D W = scalar • W)
    (hWi : matrixDerivation D Wi = -(scalar • Wi)) :
    ∀ a b c d : Log, D (W a b * Wi c d) = 0 := by
  intro a b c d
  have hw := congrArg (fun A : Matrix Log Log K => A a b) hW
  have hwi := congrArg (fun A : Matrix Log Log K => A c d) hWi
  change D (W a b) = scalar * W a b at hw
  change D (Wi c d) = -(scalar * Wi c d) at hwi
  rw [D.leibniz, hw, hwi]
  simp only [smul_eq_mul]
  ring

/--
Gauge-only compression kills every coordinate of the logical conjugation
action. The compression premise must still be established from the concrete
circuit and code-distance hypotheses.
-/
theorem encoded_logarithmic_rigidity [Nonempty Gauge]
    (D : Derivation F K K)
    (E : Matrix (Log × Gauge) Phys K) (V : Matrix Phys (Log × Gauge) K)
    (U Ui : Matrix Phys Phys K) (W Wi : Matrix Log Log K)
    (Z Zi M : Matrix Gauge Gauge K)
    (hEV : E * V = 1)
    (hE : matrixDerivation D E = 0) (hV : matrixDerivation D V = 0)
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (hWWi : W * Wi = 1) (hWiW : Wi * W = 1)
    (hZZi : Z * Zi = 1) (hZiZ : Zi * Z = 1)
    (hencoded : U * V = V * (W ⊗ₖ Z))
    (hdual : E * U = (W ⊗ₖ Z) * E)
    (hcompression : E * (matrixDerivation D U * Ui) * V =
      (1 : Matrix Log Log K) ⊗ₖ M) :
    ∃ scalar : K,
      matrixDerivation D W * Wi = scalar • (1 : Matrix Log Log K) ∧
      matrixDerivation D W = scalar • W ∧
      matrixDerivation D Wi = -(scalar • Wi) ∧
      ∀ a b c d : Log, D (W a b * Wi c d) = 0 := by
  have hgenerator := encoded_logarithmic_generator D E V U Ui W Wi Z Zi
    hEV hE hV hUUi hUiU hWWi hWiW hZZi hZiZ hencoded hdual
  have htensor : (matrixDerivation D W * Wi) ⊗ₖ (1 : Matrix Gauge Gauge K) +
      (1 : Matrix Log Log K) ⊗ₖ (matrixDerivation D Z * Zi) =
        (1 : Matrix Log Log K) ⊗ₖ M := hgenerator.symm.trans hcompression
  obtain ⟨scalar, hscalar⟩ := scalarity_of_tensor_generator_overField
    (matrixDerivation D W * Wi) (matrixDerivation D Z * Zi) M htensor
  have hdW := matrixDerivation_of_scalar_logarithmic_derivative D W Wi scalar hWiW hscalar
  have hdWi := matrixDerivation_inverse_of_scalar_derivative D W Wi scalar hWWi hWiW hdW
  exact ⟨scalar, hscalar, hdW, hdWi,
    projective_coordinates_derivation_zero_of_scalar_derivatives D W Wi scalar hdW hdWi⟩

theorem encoded_projective_coordinates_derivation_zero [Nonempty Gauge]
    (D : Derivation F K K)
    (E : Matrix (Log × Gauge) Phys K) (V : Matrix Phys (Log × Gauge) K)
    (U Ui : Matrix Phys Phys K) (W Wi : Matrix Log Log K)
    (Z Zi M : Matrix Gauge Gauge K)
    (hEV : E * V = 1)
    (hE : matrixDerivation D E = 0) (hV : matrixDerivation D V = 0)
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (hWWi : W * Wi = 1) (hWiW : Wi * W = 1)
    (hZZi : Z * Zi = 1) (hZiZ : Zi * Z = 1)
    (hencoded : U * V = V * (W ⊗ₖ Z))
    (hdual : E * U = (W ⊗ₖ Z) * E)
    (hcompression : E * (matrixDerivation D U * Ui) * V =
      (1 : Matrix Log Log K) ⊗ₖ M) :
    ∀ a b c d : Log, D (W a b * Wi c d) = 0 := by
  obtain ⟨scalar, hscalar, hdW, hdWi, hcoords⟩ :=
    encoded_logarithmic_rigidity D E V U Ui W Wi Z Zi M
      hEV hE hV hUUi hUiU hWWi hWiW hZZi hZiZ hencoded hdual hcompression
  exact hcoords

end CriticalDepth
end Merged_AlgebraicRigidity

/- ArithmeticExamples -/
section Merged_ArithmeticExamples
/-! Real calls of arithmetic dependencies, not examples of quantum codes. -/

namespace CriticalDepth.ArithmeticExamples

open CriticalDepth.Arithmetic

theorem binary_distance_eight_depth_four : 4 < criticalDepth 2 8 := by
  apply (below_threshold_iff 2 8 4 (by decide)).mpr
  decide

theorem binary_distance_eight_depth_five : ¬ 5 < criticalDepth 2 8 := by
  intro h
  have hp := (below_threshold_iff 2 8 5 (by decide)).mp h
  have hn : ¬ 2 ^ ceilHalf 5 < 8 := by decide
  exact hn hp

theorem ternary_distance_eight_compression : compressedWeight 3 8 1 = 3 := by
  decide

theorem binary_distance_eight_compression_bound :
    compressedWeight 2 8 (Nat.clog 2 8 - 1) ≤ 2 := by
  exact compressedWeight_at_clog_pred_le 2 8 (by decide) (by decide)

theorem middle_layer_call : min 3 (4 - 3 + 1) ≤ ceilHalf 4 := by
  exact layer_min_le_ceilHalf 4 3 (by decide) (by decide)

theorem synthesis_call :
    (Nat.clog 3 8 - 1) + 1 + (Nat.clog 3 8 - 1) = criticalDepth 3 8 := by
  exact synthesis_depth_at_clog 3 8 (by decide) (by decide)

theorem logarithm_bridge_call :
    Nat.clog 3 8 = ⌈Real.log (8 : ℝ) / Real.log (3 : ℝ)⌉₊ := by
  exact clog_eq_natCeil_log 3 8

theorem unary_at_depth_one_thousand : (1 : ℕ) ^ ceilHalf 1000 < 2 := by
  exact unary_cone_bound 2 1000 (by decide)

theorem arity_at_least_distance_call : Nat.clog 8 8 = 1 := by
  exact clog_eq_one_of_distance_le_arity 8 8 (by decide) (by decide) (by decide)

end CriticalDepth.ArithmeticExamples
end Merged_ArithmeticExamples

/- Compression -/
section Merged_Compression
/-!
The two-sided frame-transfer step and logical scalarity.

Rectangular encoding matrices use `conjTranspose` explicitly. No isometry
hypothesis is needed for the frame identity itself. The later specialization
uses unitary logical and gauge factors to undo the change of frame.
-/

namespace CriticalDepth

open Matrix
open scoped Kronecker

variable {Phys Code Log Gauge : Type*}
variable [Fintype Phys] [DecidableEq Phys]
variable [Fintype Code] [DecidableEq Code]
variable [Fintype Log] [DecidableEq Log]
variable [Fintype Gauge] [DecidableEq Gauge]

theorem encoded_adjoint
    (U : Operator Phys) (V : Matrix Phys Code ℂ) (T : Operator Code)
    (hencoded : U * V = V * T) :
    V.conjTranspose * U.conjTranspose = T.conjTranspose * V.conjTranspose := by
  have h := congrArg Matrix.conjTranspose hencoded
  simpa only [Matrix.conjTranspose_mul] using h

/-- Compression in the backward frame is conjugation of forward compression. -/
theorem compressed_backward_frame
    (U H : Operator Phys) (V : Matrix Phys Code ℂ) (T : Operator Code)
    (hencoded : U * V = V * T) :
    V.conjTranspose * U.conjTranspose * H * U * V =
      T.conjTranspose * (V.conjTranspose * H * V) * T := by
  calc
    V.conjTranspose * U.conjTranspose * H * U * V =
        (V.conjTranspose * U.conjTranspose) * H * (U * V) := by
          simp only [Matrix.mul_assoc]
    _ = (T.conjTranspose * V.conjTranspose) * H * (V * T) := by
      rw [encoded_adjoint U V T hencoded, hencoded]
    _ = T.conjTranspose * (V.conjTranspose * H * V) * T := by
      simp only [Matrix.mul_assoc]

theorem compressed_forward_of_backward
    (U H : Operator Phys) (V : Matrix Phys Code ℂ) (T B : Operator Code)
    (hencoded : U * V = V * T)
    (hT : T * T.conjTranspose = 1)
    (hbackward : V.conjTranspose * U.conjTranspose * H * U * V = B) :
    V.conjTranspose * H * V = T * B * T.conjTranspose := by
  have hb : T.conjTranspose * (V.conjTranspose * H * V) * T = B := by
    rw [← compressed_backward_frame U H V T hencoded]
    exact hbackward
  calc
    V.conjTranspose * H * V =
        (T * T.conjTranspose) * (V.conjTranspose * H * V) *
          (T * T.conjTranspose) := by rw [hT]; simp
    _ = T * (T.conjTranspose * (V.conjTranspose * H * V) * T) * T.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = T * B * T.conjTranspose := by rw [hb]

theorem conjTranspose_kronecker_operators
    (W : Operator Log) (Z : Operator Gauge) :
    (W ⊗ₖ Z).conjTranspose = W.conjTranspose ⊗ₖ Z.conjTranspose := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.conjTranspose_apply, Matrix.kronecker_apply, map_mul, mul_comm]

theorem kronecker_right_unitary
    (W : Operator Log) (Z : Operator Gauge)
    (hW : W * W.conjTranspose = 1) (hZ : Z * Z.conjTranspose = 1) :
    (W ⊗ₖ Z) * (W ⊗ₖ Z).conjTranspose = 1 := by
  calc
    (W ⊗ₖ Z) * (W ⊗ₖ Z).conjTranspose =
        (W ⊗ₖ Z) * (W.conjTranspose ⊗ₖ Z.conjTranspose) := by
          rw [conjTranspose_kronecker_operators]
    _ = (W * W.conjTranspose) ⊗ₖ (Z * Z.conjTranspose) :=
      (Matrix.mul_kronecker_mul W W.conjTranspose Z Z.conjTranspose).symm
    _ = 1 := by rw [hW, hZ, Matrix.one_kronecker_one]

theorem gauge_kronecker_conjugation
    (W : Operator Log) (Z N : Operator Gauge)
    (hW : W * W.conjTranspose = 1) :
    (W ⊗ₖ Z) * ((1 : Operator Log) ⊗ₖ N) * (W ⊗ₖ Z).conjTranspose =
      (1 : Operator Log) ⊗ₖ (Z * N * Z.conjTranspose) := by
  calc
    (W ⊗ₖ Z) * ((1 : Operator Log) ⊗ₖ N) * (W ⊗ₖ Z).conjTranspose =
        ((W * 1) ⊗ₖ (Z * N)) * (W.conjTranspose ⊗ₖ Z.conjTranspose) := by
          rw [← Matrix.mul_kronecker_mul W (1 : Operator Log) Z N,
            conjTranspose_kronecker_operators]
    _ = ((W * 1) * W.conjTranspose) ⊗ₖ ((Z * N) * Z.conjTranspose) :=
      (Matrix.mul_kronecker_mul (W * 1) W.conjTranspose (Z * N) Z.conjTranspose).symm
    _ = (1 : Operator Log) ⊗ₖ (Z * N * Z.conjTranspose) := by
      rw [mul_one, hW]

/--
The manuscript's backward-detectable insertion has gauge-only compression in
the forward frame. The physical-unitary hypothesis is retained explicitly;
the matrix identity in fact needs only the encoded equation and unitarity of
the two encoded factors.
-/
theorem gauge_frame_transfer
    (U H : Operator Phys) (V : Matrix Phys (Log × Gauge) ℂ)
    (W : Operator Log) (Z N : Operator Gauge)
    (_hU : IsUnitary U) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : U * V = V * (W ⊗ₖ Z))
    (hbackward : V.conjTranspose * U.conjTranspose * H * U * V =
      (1 : Operator Log) ⊗ₖ N) :
    V.conjTranspose * H * V =
      (1 : Operator Log) ⊗ₖ (Z * N * Z.conjTranspose) := by
  have hWright : W * W.conjTranspose = 1 := hW.2
  have hZright : Z * Z.conjTranspose = 1 := hZ.2
  calc
    V.conjTranspose * H * V =
        (W ⊗ₖ Z) * ((1 : Operator Log) ⊗ₖ N) * (W ⊗ₖ Z).conjTranspose := by
          exact compressed_forward_of_backward U H V (W ⊗ₖ Z) ((1 : Operator Log) ⊗ₖ N)
            hencoded (kronecker_right_unitary W Z hWright hZright) hbackward
    _ = (1 : Operator Log) ⊗ₖ (Z * N * Z.conjTranspose) :=
      gauge_kronecker_conjugation W Z N hWright

/--
An individual gauge diagonal block already forces logical scalarity.
Consequently this statement needs no partial-trace normalization or division.
-/
theorem scalarity_of_tensor_generator
    [Nonempty Gauge] (A : Operator Log) (B M : Operator Gauge)
    (h : A ⊗ₖ (1 : Operator Gauge) + (1 : Operator Log) ⊗ₖ B =
      (1 : Operator Log) ⊗ₖ M) : IsScalar A := by
  classical
  let j : Gauge := Classical.choice inferInstance
  refine ⟨M j j - B j j, ?_⟩
  ext i k
  have hh := congrArg (fun X : Operator (Log × Gauge) => X (i, j) (k, j)) h
  by_cases hik : i = k
  · subst k
    simp [Matrix.kronecker_apply] at hh ⊢
    linear_combination hh
  · simpa [Matrix.kronecker_apply, Matrix.one_apply, hik] using hh

end CriticalDepth
end Merged_Compression

/- FieldConstants -/
section Merged_FieldConstants
/-!
# Differential constants in characteristic-zero field extensions

The principal statement says that an element annihilated by every base-linear
derivation of a characteristic-zero field extension is algebraic over the
base field. The argument includes a purported transcendental element in a
transcendence basis and extends its polynomial partial derivation through
localization and the separable algebraic extension. The extension mechanism
is developed in `CriticalDepth.DerivationExtension`.

The preceding differential-structure lemmas also record finite-dimensional
extension and uniqueness. No finite-generation hypothesis on the ambient
field is used in the principal statement. In particular,
`Algebra.FiniteType` on the final field is not used as a substitute for
finite generation as a field extension.
-/

namespace CriticalDepth

universe u v w

/-- The differential structure whose derivation is identically zero. -/
def zeroDifferential (R : Type u) [CommRing R] : Differential R :=
  ⟨0⟩

/-- Compatibility of a differential structure with a constant base field. -/
def CompatibleWithZero
    (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    (d : Differential K) : Prop :=
  letI : Differential F := zeroDifferential F
  letI : Differential K := d
  DifferentialAlgebra F K

/-- An element is constant for every derivation extending the zero
derivation of the base field. -/
def IsDifferentialConstant
    (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    (x : K) : Prop :=
  ∀ d : Differential K,
    CompatibleWithZero F K d → @Differential.deriv K _ d x = 0

theorem zeroDifferential_compatible
    (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] :
    CompatibleWithZero F K (zeroDifferential K) := by
  letI : Differential F := zeroDifferential F
  letI : Differential K := zeroDifferential K
  change DifferentialAlgebra F K
  refine ⟨?_⟩
  intro a
  change (0 : K) = algebraMap F K (0 : F)
  exact (map_zero (algebraMap F K)).symm

/-- Every scalar from the base field is a differential constant. -/
theorem isDifferentialConstant_algebraMap
    (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    (a : F) :
    IsDifferentialConstant F K (algebraMap F K a) := by
  intro d h
  letI : Differential F := zeroDifferential F
  letI : Differential K := d
  letI : DifferentialAlgebra F K := h
  change Differential.deriv (algebraMap F K a) = 0
  rw [DifferentialAlgebra.deriv_algebraMap]
  change algebraMap F K (0 : F) = 0
  exact map_zero (algebraMap F K)

/-- A differential structure extends across a finite-dimensional extension of
characteristic-zero fields. This is the actual existence statement used by
the proposed differential-constants argument. -/
theorem exists_compatible_differential
    (F : Type u) (K : Type v)
    [Field F] [Differential F] [CharZero F]
    [Field K] [Algebra F K] [FiniteDimensional F K] :
    ∃ d : Differential K, letI := d; DifferentialAlgebra F K := by
  refine ⟨Differential.differentialFiniteDimensional F K, ?_⟩
  exact Differential.differentialAlgebraFiniteDimensional (F := F) (K := K)

/-- Finite-dimensional extensions of a constant characteristic-zero field
have no nonzero compatible derivation. This is the algebraic direction of
the intended differential-constants criterion. -/
theorem isDifferentialConstant_of_finiteDimensional
    (F : Type u) (K : Type v)
    [Field F] [CharZero F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (x : K) :
    IsDifferentialConstant F K x := by
  intro d h
  letI : Differential F := zeroDifferential F
  letI : Unique {e : Differential K // CompatibleWithZero F K e} :=
    Differential.uniqueDifferentialAlgebraFiniteDimensional (F := F) (K := K)
  have heq :
      (⟨d, h⟩ : {e : Differential K // CompatibleWithZero F K e}) =
        ⟨zeroDifferential K, zeroDifferential_compatible F K⟩ :=
    Subsingleton.elim _ _
  have hd : d = zeroDifferential K := congrArg Subtype.val heq
  rw [hd]
  rfl

section DerivationConstants

open scoped IntermediateField.algebraAdjoinAdjoin

variable (F : Type u) (K : Type v)
variable [Field F] [Field K] [CharZero K] [Algebra F K]

/-- A transcendence-basis polynomial algebra maps formally etale to the
ambient characteristic-zero field: first localize to its field of
fractions, then use the separable algebraic extension. -/
theorem formallyEtale_adjoin_of_transcendenceBasis
    {ι : Type w} (b : ι → K) (hb : IsTranscendenceBasis F b) :
    Algebra.FormallyEtale (Algebra.adjoin F (Set.range b)) K := by
  let S := Algebra.adjoin F (Set.range b)
  let L := IntermediateField.adjoin F (Set.range b)
  letI : Algebra S L := by
    change Algebra (Algebra.adjoin F (Set.range b))
      (IntermediateField.adjoin F (Set.range b))
    infer_instance
  letI : IsScalarTower S L K := by
    change IsScalarTower (Algebra.adjoin F (Set.range b))
      (IntermediateField.adjoin F (Set.range b)) K
    infer_instance
  letI : IsFractionRing S L := by
    change IsFractionRing (Algebra.adjoin F (Set.range b))
      (IntermediateField.adjoin F (Set.range b))
    infer_instance
  letI : Algebra.IsAlgebraic L K := hb.isAlgebraic_field
  letI : Algebra.IsSeparable L K := inferInstance
  letI : Algebra.FormallyEtale L K :=
    Algebra.FormallyEtale.of_isSeparable L K
  letI : Algebra.FormallyEtale S L :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  exact Algebra.FormallyEtale.comp S L K

/-- In characteristic zero, an element annihilated by every base-linear
derivation is algebraic over the base field. No finite-generation
hypothesis on the ambient field is required. -/
theorem isAlgebraic_of_forall_derivation_eq_zero
    (a : K) (h : ∀ d : Derivation F K K, d a = 0) :
    IsAlgebraic F a := by
  classical
  by_contra ha
  have htrans : Transcendental F a := ha
  have hsingle : AlgebraicIndepOn F id ({a} : Set K) := by
    letI : Subsingleton ({a} : Set K) := ⟨by
      intro x y
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp x.property).trans
        (Set.mem_singleton_iff.mp y.property).symm⟩
    change AlgebraicIndependent F (Subtype.val : ({a} : Set K) → K)
    exact (algebraicIndependent_singleton_iff
      (R := F) (x := (Subtype.val : ({a} : Set K) → K))
      (⟨a, by simp⟩ : ({a} : Set K))).2 htrans
  obtain ⟨t, hst, hb⟩ := exists_isTranscendenceBasis_superset hsingle
  let i : t := ⟨a, hst (by simp)⟩
  let b : t → K := Subtype.val
  let S := Algebra.adjoin F (Set.range b)
  let e : MvPolynomial t F ≃ₐ[F] S := hb.1.aevalEquiv
  letI : Algebra.FormallyEtale S K :=
    formallyEtale_adjoin_of_transcendenceBasis F K b hb
  let d : Derivation F K K :=
    polynomialCoordinateDerivationViaEquiv F S K t e i
  have hcoord : algebraMap S K (e (MvPolynomial.X i)) = a := by
    change algebraMap S K (hb.1.aevalEquiv (MvPolynomial.X i)) = a
    rw [hb.1.algebraMap_aevalEquiv]
    simp [i]
  have hdi : d (algebraMap S K (e (MvPolynomial.X i))) = 1 :=
    polynomialCoordinateDerivationViaEquiv_X F S K t e i
  rw [hcoord] at hdi
  exact one_ne_zero (hdi.symm.trans (h d))

end DerivationConstants

end CriticalDepth
end Merged_FieldConstants

/- ManuscriptStatements -/
section Merged_ManuscriptStatements
/-!
# Concrete manuscript objects and original proof obligations

Source SHA-256: ec18f629bd6bfc770f470d71ed995de2743d1bf1368dfee7a4366edb43ac3138.
The definitions `theoremOne` and `theoremTwo` below RECORD propositions. They
are not proof declarations, axioms, or accepted proofs of the manuscript.
Their status remains open until separately named theorems establish them.

All matrix scalars are complex. The physical tensor basis retains every site.
Logical equivalence removes one global unit-modulus scalar. Correctability
quantifies over every supported operator, not just Pauli operators.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Kronecker BigOperators

abbrev PhysicalBasis (n : ℕ) (dim : Fin n → ℕ) := (i : Fin n) → Fin (dim i)

abbrev LocalBasis {n : ℕ} (dim : Fin n → ℕ) (S : Finset (Fin n)) :=
  (i : S) → Fin (dim i.1)

/-- Exact tensor-local embedding, with the identity on every complementary site. -/
def localEmbed {n : ℕ} {dim : Fin n → ℕ} (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) : Operator (PhysicalBasis n dim) := by
  classical
  exact fun x y =>
    if ∀ i, i ∉ S → x i = y i then
      A (fun i => x i.1) (fun i => y i.1)
    else 0

def SupportedOn {n : ℕ} {dim : Fin n → ℕ}
    (O : Operator (PhysicalBasis n dim)) (S : Finset (Fin n)) : Prop :=
  ∃ A : Operator (LocalBasis dim S), O = localEmbed S A

/-- The logical index precedes the gauge index, as in V : H_L ⊗ H_G → H. -/
structure Code (n : ℕ) (dim : Fin n → ℕ) (K g : ℕ) where
  encoding : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ
  isometry : encoding.conjTranspose * encoding = 1

def GaugeOnly {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (O : Operator (PhysicalBasis n dim)) : Prop :=
  ∃ M : Operator (Fin g),
    C.encoding.conjTranspose * O * C.encoding = (1 : Operator (Fin K)) ⊗ₖ M

def DetectsBelow {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d →
    ∀ O : Operator (PhysicalBasis n dim), SupportedOn O S → GaugeOnly C O

/-- Actual distance includes an undetectable operator of precisely this weight. -/
def HasActualDistance {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (d : ℕ) : Prop :=
  DetectsBelow C d ∧ ∃ S : Finset (Fin n), S.card = d ∧
    ∃ O : Operator (PhysicalBasis n dim), SupportedOn O S ∧ ¬ GaugeOnly C O

def Implements {n K g : ℕ} {dim : Fin n → ℕ} (C : Code n dim K g)
    (U : Operator (PhysicalBasis n dim)) (W : Operator (Fin K)) : Prop :=
  IsUnitary W ∧ ∃ Z : Operator (Fin g), IsUnitary Z ∧
    U * C.encoding = C.encoding * (W ⊗ₖ Z)

/-- At most n nonempty, disjoint gates, padded by supported identity gates.
The equivalence to arbitrary finite gate lists is an explicit open bridge. -/
structure Layer (n : ℕ) (dim : Fin n → ℕ) (q : ℕ) where
  support : Fin n → Finset (Fin n)
  gate : Fin n → Operator (PhysicalBasis n dim)
  disjoint : ∀ i j, i ≠ j → Disjoint (support i) (support j)
  arity : ∀ i, (support i).card ≤ q
  locality : ∀ i, SupportedOn (gate i) (support i)
  unitary : ∀ i, IsUnitary (gate i)

def Layer.eval {n q : ℕ} {dim : Fin n → ℕ} (L : Layer n dim q) :
    Operator (PhysicalBasis n dim) := (List.ofFn L.gate).reverse.prod

abbrev Circuit (n : ℕ) (dim : Fin n → ℕ) (q h : ℕ) := Fin h → Layer n dim q

def circuitEval {n q h : ℕ} {dim : Fin n → ℕ} (c : Circuit n dim q h) :
    Operator (PhysicalBasis n dim) := (List.ofFn fun i => (c i).eval).reverse.prod

def logicalImage {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (q h : ℕ) : Set (ProjectiveOperator (Fin K)) :=
  {a | ∃ c : Circuit n dim q h, ∃ W : Operator (Fin K),
    Implements C (circuitEval c) W ∧ projectiveClass W = a}

/-- Source Theorem 1, lines 253–265: primary finiteness claim, including q=1.
The finite-list/padded-layer bridge and non-density corollary remain obligations. -/
def theoremOne : Prop :=
  ∀ (n K g d : ℕ) (dim : Fin n → ℕ), 1 ≤ n → 2 ≤ K → 1 ≤ g → 2 ≤ d →
    ∀ C : Code n dim K g, DetectsBelow C d →
      ∀ q h : ℕ,
        ((2 ≤ q ∧ h < Arithmetic.criticalDepth q d) ∨ q = 1) →
        (logicalImage C q h).Finite

def hInfinity {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (q : ℕ) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, r = (h : ℕ∞) ∧ (logicalImage C q h).Infinite}

abbrev QubitBasis (n : ℕ) := PhysicalBasis n (fun _ => 2)

inductive SinglePauli where
  | I | X | Y | Z
  deriving DecidableEq

instance : Fintype SinglePauli where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

def SinglePauli.matrix : SinglePauli → Operator (Fin 2)
  | .I => 1
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

def pauliMatrix {n : ℕ} (phase : Fin 4) (p : Fin n → SinglePauli) :
    Operator (QubitBasis n) :=
  fun x y => Complex.I ^ phase.val * ∏ i, (p i).matrix (x i) (y i)

def IsPauli {n : ℕ} (U : Operator (QubitBasis n)) : Prop :=
  ∃ phase : Fin 4, ∃ p : Fin n → SinglePauli, U = pauliMatrix phase p

/-- Stabilizer subspace as the simultaneous +1 eigenspace of a Pauli subgroup. -/
def IsStabilizer {n k : ℕ} (C : Code n (fun _ => 2) (2 ^ k) 1) : Prop :=
  ∃ S : Subgroup (Matrix.unitaryGroup (QubitBasis n) ℂ),
    (∀ U ∈ S, IsPauli (U : Operator (QubitBasis n))) ∧
    Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, (U : Operator (QubitBasis n)).mulVec v = v}

def HasContinuousLogicalSubgroup {n K : ℕ} (C : Code n (fun _ => 2) K 1)
    (q h : ℕ) : Prop :=
  ∃ W : ℝ → Operator (Fin K), Continuous W ∧
    (∀ t, IsUnitary (W t)) ∧ W 0 = 1 ∧
    (∀ s t, W (s + t) = W s * W t) ∧
    (∃ t, ¬ ProjectivelyEquivalent (W t) 1) ∧
    (∀ t, projectiveClass (W t) ∈ logicalImage C q h)

/-- Source Theorem 2, lines 403–412. This is an OPEN proposition, not a proof. -/
def theoremTwo : Prop :=
  ∀ (n k d q : ℕ), 1 ≤ k → 2 ≤ d → 2 ≤ q →
    ∀ C : Code n (fun _ => 2) (2 ^ k) 1,
      IsStabilizer C → HasActualDistance C d →
        hInfinity C q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
        HasContinuousLogicalSubgroup C q (Arithmetic.criticalDepth q d)

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_ManuscriptStatements

/- ProjectiveFaithfulness -/
section Merged_ProjectiveFaithfulness
/-!
# Faithfulness of conjugation modulo one global phase

The quantified conjugation test uses every complex matrix. Its equivalent
coordinate matrix is an explicit finite array, so finiteness of this array's
image transfers to the manuscript's actual global-phase quotient.
-/

noncomputable section

namespace CriticalDepth

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixUnit (j k : ι) : Operator ι :=
  fun a b => if a = j ∧ b = k then 1 else 0

theorem scalar_of_commutes_matrixUnits [Nonempty ι]
    (T : Operator ι)
    (hcomm : ∀ j k : ι, T * matrixUnit j k = matrixUnit j k * T) : IsScalar T := by
  classical
  let k : ι := Classical.choice inferInstance
  refine ⟨T k k, ?_⟩
  ext i j
  have hh := congrArg (fun A : Operator ι => A i k) (hcomm j k)
  by_cases hij : i = j
  · subst j
    simpa [matrixUnit, Matrix.mul_apply, Matrix.one_apply, mul_ite, ite_mul] using hh
  · simpa [matrixUnit, Matrix.mul_apply, Matrix.one_apply, hij, mul_ite, ite_mul] using hh

theorem scalar_of_commutes_all [Nonempty ι]
    (T : Operator ι) (hcomm : ∀ M : Operator ι, T * M = M * T) : IsScalar T := by
  apply scalar_of_commutes_matrixUnits T
  intro j k
  exact hcomm (matrixUnit j k)

theorem unitary_smul_phase [Nonempty ι]
    {U V : Operator ι} {z : ℂ} (hU : IsUnitary U) (hV : IsUnitary V)
    (hUV : U = z • V) : star z * z = 1 := by
  classical
  have hu := hU.1
  rw [hUV] at hu
  have hnorm : (star z * z) • (1 : Operator ι) = 1 := by
    simpa [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hV.1, mul_comm] using hu
  let i : ι := Classical.choice inferInstance
  have hdiag := congrArg (fun A : Operator ι => A i i) hnorm
  simpa using hdiag

def conjugation (U M : Operator ι) : Operator ι := U * M * star U

theorem projectivelyEquivalent_conjugation_eq
    {U V : Operator ι} (h : ProjectivelyEquivalent U V) (M : Operator ι) :
    conjugation U M = conjugation V M := by
  obtain ⟨z, hz, rfl⟩ := h
  simp only [conjugation, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  change (star z * z) • (V * M * star V) = V * M * star V
  rw [hz, one_smul]

theorem unitary_conjugation_eq_iff_projectivelyEquivalent [Nonempty ι]
    (U V : Operator ι) (hU : IsUnitary U) (hV : IsUnitary V) :
    (∀ M : Operator ι, conjugation U M = conjugation V M) ↔
      ProjectivelyEquivalent U V := by
  constructor
  · intro hconj
    let T : Operator ι := star V * U
    have hcomm : ∀ M : Operator ι, T * M = M * T := by
      intro M
      calc
        T * M = star V * (U * M * star U) * U := by
          simp only [T, Matrix.mul_assoc, hU.1, mul_one]
        _ = star V * (V * M * star V) * U := by
          rw [show U * M * star U = V * M * star V from hconj M]
        _ = M * T := by
          simp only [T, ← Matrix.mul_assoc, hV.1, one_mul]
    obtain ⟨z, hT⟩ := scalar_of_commutes_all T hcomm
    have hUV : U = z • V := by
      calc
        U = (V * star V) * U := by rw [hV.2]; simp
        _ = V * (star V * U) := by rw [Matrix.mul_assoc]
        _ = V * T := rfl
        _ = V * (z • (1 : Operator ι)) := by rw [hT]
        _ = z • V := by simp [mul_smul_comm]
    exact ⟨z, unitary_smul_phase hU hV hUV, hUV⟩
  · intro h M
    exact projectivelyEquivalent_conjugation_eq h M

/-- The matrix of conjugation on matrix units, with output and input index pairs. -/
def conjugationCoordinates (U : Operator ι) : Operator (ι × ι) :=
  fun p r => U p.1 r.1 * (star U) r.2 p.2

theorem conjugationCoordinates_eq_iff
    (U V : Operator ι) : conjugationCoordinates U = conjugationCoordinates V ↔
      ∀ M : Operator ι, conjugation U M = conjugation V M := by
  classical
  constructor
  · intro hc M
    ext i k
    simp only [conjugation, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro j hj
    have hh := congrArg (fun A : Operator (ι × ι) => A (i, k) (j, l)) hc
    change U i j * (star U) l k = V i j * (star V) l k at hh
    calc
      U i j * M j l * (star U) l k = M j l * (U i j * (star U) l k) := by ring
      _ = M j l * (V i j * (star V) l k) := by rw [hh]
      _ = V i j * M j l * (star V) l k := by ring
  · intro h
    ext ⟨i, k⟩ ⟨j, l⟩
    have hh := congrArg (fun A : Operator ι => A i k) (h (matrixUnit j l))
    simpa [conjugationCoordinates, conjugation, matrixUnit, Matrix.mul_apply,
      ite_and, mul_ite, ite_mul] using hh

theorem unitary_conjugationCoordinates_eq_iff_projectivelyEquivalent [Nonempty ι]
    (U V : Operator ι) (hU : IsUnitary U) (hV : IsUnitary V) :
    conjugationCoordinates U = conjugationCoordinates V ↔ ProjectivelyEquivalent U V := by
  exact (conjugationCoordinates_eq_iff U V).trans
    (unitary_conjugation_eq_iff_projectivelyEquivalent U V hU hV)

/-- Finite coordinate images give finite images in the exact global-phase quotient. -/
theorem finite_projectiveImage_of_finite_conjugationCoordinates [Nonempty ι]
    (S : Set (Operator ι)) (hunit : ∀ U ∈ S, IsUnitary U)
    (hfinite : (conjugationCoordinates '' S).Finite) :
    (projectiveClass '' S).Finite := by
  classical
  let chooseClass : Operator (ι × ι) → ProjectiveOperator ι := fun A =>
    if h : ∃ U : Operator ι, U ∈ S ∧ conjugationCoordinates U = A then
      projectiveClass (Classical.choose h)
    else projectiveClass (1 : Operator ι)
  have hchoose (U : Operator ι) (hUS : U ∈ S) :
      chooseClass (conjugationCoordinates U) = projectiveClass U := by
    dsimp only [chooseClass]
    split_ifs with h
    · have hv := Classical.choose_spec h
      have hp : ProjectivelyEquivalent (Classical.choose h) U :=
        (unitary_conjugationCoordinates_eq_iff_projectivelyEquivalent
          (Classical.choose h) U (hunit _ hv.1) (hunit U hUS)).mp hv.2
      exact Quotient.sound hp
    · exact False.elim (h ⟨U, hUS, rfl⟩)
  refine (hfinite.image chooseClass).subset ?_
  rintro a ⟨U, hUS, rfl⟩
  exact ⟨conjugationCoordinates U, ⟨U, hUS, rfl⟩, hchoose U hUS⟩

end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_ProjectiveFaithfulness

/- Rotations -/
section Merged_Rotations
/-!
Rotation lemmas for a concrete Hermitian involution. These are dependencies of
the manuscript's upper construction, not a formalization of its circuit or
stabilizer-code hypotheses.
-/

namespace CriticalDepth

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def rotation (P : Operator ι) (t : ℝ) : Operator ι :=
  affine P (Real.cos t : ℂ) (Complex.I * (Real.sin t : ℂ))

theorem imag_mul_imag (a b : ℂ) :
    (Complex.I * a) * (Complex.I * b) = -(a * b) := by
  calc
    (Complex.I * a) * (Complex.I * b) = (Complex.I * Complex.I) * (a * b) := by ring
    _ = -(a * b) := by rw [Complex.I_mul_I]; ring

@[simp] theorem rotation_zero (P : Operator ι) : rotation P 0 = 1 := by
  simp [rotation, affine]

theorem rotation_add {P : Operator ι} (hP : P * P = 1) (s t : ℝ) :
    rotation P (s + t) = rotation P s * rotation P t := by
  rw [rotation, rotation, rotation, affine_mul hP]
  have hc : (Real.cos (s + t) : ℂ) =
      (Real.cos s : ℂ) * (Real.cos t : ℂ) +
        (Complex.I * (Real.sin s : ℂ)) * (Complex.I * (Real.sin t : ℂ)) := by
    rw [imag_mul_imag, Real.cos_add]
    push_cast
    ring
  have hs : Complex.I * (Real.sin (s + t) : ℂ) =
      (Real.cos s : ℂ) * (Complex.I * (Real.sin t : ℂ)) +
        (Complex.I * (Real.sin s : ℂ)) * (Real.cos t : ℂ) := by
    rw [Real.sin_add]
    push_cast
    ring
  rw [hc, hs]

theorem star_rotation {P : Operator ι} (hP : star P = P) (t : ℝ) :
    star (rotation P t) = rotation P (-t) := by
  have hc : star (Real.cos t : ℂ) = (Real.cos t : ℂ) :=
    Complex.conj_ofReal (Real.cos t)
  have hs : star (Real.sin t : ℂ) = (Real.sin t : ℂ) :=
    Complex.conj_ofReal (Real.sin t)
  have hI : star Complex.I = -Complex.I := by simp
  have hb : star (Complex.I * (Real.sin t : ℂ)) =
      Complex.I * (Real.sin (-t) : ℂ) := by
    rw [star_mul, hs, hI, Real.sin_neg]
    simp only [Complex.ofReal_neg]
    ring
  rw [rotation, star_affine hP, rotation, hc, hb, Real.cos_neg]

theorem rotation_isUnitary {P : Operator ι} (hself : star P = P)
    (hsq : P * P = 1) (t : ℝ) : IsUnitary (rotation P t) := by
  constructor
  · rw [star_rotation hself, ← rotation_add hsq, neg_add_cancel, rotation_zero]
  · rw [star_rotation hself, ← rotation_add hsq, add_neg_cancel, rotation_zero]

theorem continuous_rotation (P : Operator ι) : Continuous (rotation P) := by
  unfold rotation affine
  fun_prop

@[simp] theorem rotation_pi_div_two (P : Operator ι) :
    rotation P (Real.pi / 2) = Complex.I • P := by
  simp [rotation, affine]

theorem rotation_pi_div_two_not_isScalar {P : Operator ι} (hP : ¬ IsScalar P) :
    ¬ IsScalar (rotation P (Real.pi / 2)) := by
  rw [rotation_pi_div_two]
  intro h
  exact hP (isScalar_of_smul Complex.I_ne_zero h)

theorem rotation_pi_div_two_not_projectivelyEquivalent_one
    {P : Operator ι} (hP : ¬ IsScalar P) :
    ¬ ProjectivelyEquivalent (rotation P (Real.pi / 2)) 1 := by
  intro h
  exact rotation_pi_div_two_not_isScalar hP (projectivelyEquivalent_one_isScalar h)

/-- A concrete nontrivial continuous one-parameter unitary family. -/
theorem rotation_one_parameter_family {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hP : ¬ IsScalar P) :
    Continuous (rotation P) ∧
      rotation P 0 = 1 ∧
      (∀ s t : ℝ, rotation P (s + t) = rotation P s * rotation P t) ∧
      (∀ t : ℝ, IsUnitary (rotation P t)) ∧
      ¬ ProjectivelyEquivalent (rotation P (Real.pi / 2)) 1 := by
  exact ⟨continuous_rotation P, rotation_zero P, rotation_add hsq,
    rotation_isUnitary hself hsq, rotation_pi_div_two_not_projectivelyEquivalent_one hP⟩

theorem affine_isUnitary {P : Operator ι} (hself : star P = P)
    (hsq : P * P = 1) {a b : ℂ}
    (hnorm : star a * a + star b * b = 1)
    (hcross : star a * b + star b * a = 0) : IsUnitary (affine P a b) := by
  constructor
  · rw [star_affine hself, affine_mul hsq, hnorm, hcross]
    simp [affine]
  · rw [star_affine hself, affine_mul hsq]
    have hn : a * star a + b * star b = 1 := by simpa [mul_comm] using hnorm
    have hc : a * star b + b * star a = 0 := by simpa [mul_comm, add_comm] using hcross
    rw [hn, hc]
    simp [affine]

noncomputable def rationalScale (r : ℕ) : ℂ :=
  ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℝ) : ℂ)⁻¹

theorem rationalScale_ne_zero (r : ℕ) : rationalScale r ≠ 0 := by
  apply inv_ne_zero
  have hpos : 0 < Real.sqrt (1 + (r : ℝ) ^ 2) := by positivity
  exact_mod_cast ne_of_gt hpos

theorem star_rationalScale (r : ℕ) : star (rationalScale r) = rationalScale r := by
  simp [rationalScale]

theorem rationalScale_sq_mul (r : ℕ) :
    rationalScale r ^ 2 * (1 + (r : ℂ) ^ 2) = 1 := by
  let s : ℂ := (Real.sqrt (1 + (r : ℝ) ^ 2) : ℝ)
  have hsne : s ≠ 0 := by
    dsimp [s]
    have hpos : 0 < Real.sqrt (1 + (r : ℝ) ^ 2) := by positivity
    exact_mod_cast ne_of_gt hpos
  have hs : s ^ 2 = 1 + (r : ℂ) ^ 2 := by
    dsimp [s]
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + (r : ℝ) ^ 2 by positivity)
    exact_mod_cast hh
  change (s⁻¹) ^ 2 * (1 + (r : ℂ) ^ 2) = 1
  rw [← hs, ← mul_pow]
  simp [hsne]

/-- A countable family of genuine unitaries, with no matrix-exponential premise. -/
noncomputable def rationalRotation (P : Operator ι) (r : ℕ) : Operator ι :=
  affine P (rationalScale r) (rationalScale r * Complex.I * (r : ℂ))

theorem rationalRotation_isUnitary {P : Operator ι} (hself : star P = P)
    (hsq : P * P = 1) (r : ℕ) : IsUnitary (rationalRotation P r) := by
  let a : ℂ := rationalScale r
  let b : ℂ := a * Complex.I * (r : ℂ)
  have hsa : star a = a := star_rationalScale r
  have hsb : star b = -b := by
    simp [b, a, rationalScale, mul_comm, mul_left_comm, mul_assoc]
  have hbb : b * b = -(a * a * (r : ℂ) ^ 2) := by
    calc
      b * b = (Complex.I * Complex.I) * (a * a * (r : ℂ) ^ 2) := by dsimp [b]; ring
      _ = -(a * a * (r : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  apply affine_isUnitary hself hsq
  · change star a * a + star b * b = 1
    rw [hsa, hsb]
    calc
      a * a + -b * b = a ^ 2 * (1 + (r : ℂ) ^ 2) := by rw [neg_mul, hbb]; ring
      _ = 1 := rationalScale_sq_mul r
  · change star a * b + star b * a = 0
    rw [hsa, hsb]
    ring

theorem rationalRotation_projectivelyEquivalent_injective
    {P : Operator ι} (hP : ¬ IsScalar P) {r s : ℕ}
    (h : ProjectivelyEquivalent (rationalRotation P r) (rationalRotation P s)) : r = s := by
  obtain ⟨z, _, h⟩ := h
  have he : affine P (rationalScale r) (rationalScale r * Complex.I * (r : ℂ)) =
      affine P (z * rationalScale s) (z * (rationalScale s * Complex.I * (s : ℂ))) := by
    simpa [rationalRotation, affine, smul_add, smul_smul] using h
  obtain ⟨h0, h1⟩ := affine_coefficients_unique hP he
  have hprod : (rationalScale r * Complex.I) * (r : ℂ) =
      (rationalScale r * Complex.I) * (s : ℂ) := by
    calc
      (rationalScale r * Complex.I) * (r : ℂ) =
          z * (rationalScale s * Complex.I * (s : ℂ)) := h1
      _ = (z * rationalScale s) * Complex.I * (s : ℂ) := by ring
      _ = (rationalScale r * Complex.I) * (s : ℂ) := by rw [← h0]
  have hc : rationalScale r * Complex.I ≠ 0 :=
    mul_ne_zero (rationalScale_ne_zero r) Complex.I_ne_zero
  have hcast : (r : ℂ) = (s : ℂ) := mul_left_cancel₀ hc hprod
  exact_mod_cast hcast

theorem rationalRotation_classes_injective {P : Operator ι} (hP : ¬ IsScalar P) :
    Function.Injective (fun r : ℕ => projectiveClass (rationalRotation P r)) := by
  intro r s h
  exact rationalRotation_projectivelyEquivalent_injective hP (Quotient.exact h)

theorem rationalRotation_classes_infinite {P : Operator ι} (hP : ¬ IsScalar P) :
    Set.Infinite (Set.range (fun r : ℕ => projectiveClass (rationalRotation P r))) := by
  exact Set.infinite_range_of_injective (rationalRotation_classes_injective hP)

end CriticalDepth
end Merged_Rotations

/- DepthZero -/
section Merged_DepthZero
/-!
# The depth-zero specialization of the manuscript's first theorem

This module proves a special case of the original concrete logical-image
definition. It does not assume finite image, finite cells, infinitesimal
rigidity, or a circuit-synthesis principle. At depth zero, the physical
circuit evaluates to the identity. The encoding isometry then forces the
logical factor to be a scalar unitary.
-/

noncomputable section

namespace CriticalDepth

open Matrix
open scoped Kronecker

theorem projectivelyEquivalent_one_of_unitary_scalar
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Operator ι} (hW : IsUnitary W) (hscalar : IsScalar W) :
    ProjectivelyEquivalent W 1 := by
  classical
  obtain ⟨z, hz⟩ := hscalar
  refine ⟨z, ?_, hz⟩
  have hunit := hW.1
  rw [hz] at hunit
  have hnorm : (star z * z) • (1 : Operator ι) = 1 := by
    simpa [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm] using hunit
  let i : ι := Classical.choice inferInstance
  have hdiag := congrArg (fun A : Operator ι => A i i) hnorm
  simpa using hdiag

namespace Manuscript

@[simp] theorem circuitEval_depth_zero
    {n q : ℕ} {dim : Fin n → ℕ} (c : Circuit n dim q 0) :
    circuitEval c = 1 := by
  simp [circuitEval]

theorem identity_implements_projective_identity
    {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g)
    (W : Operator (Fin K)) (himpl : Implements C 1 W) :
    ProjectivelyEquivalent W 1 := by
  classical
  letI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hW, Z, hZ, hencoded⟩ := himpl
  have hencoded' : C.encoding = C.encoding * (W ⊗ₖ Z) := by
    simpa only [Matrix.one_mul] using hencoded
  have hT : W ⊗ₖ Z = 1 := by
    calc
      W ⊗ₖ Z = (C.encoding.conjTranspose * C.encoding) * (W ⊗ₖ Z) := by
        rw [C.isometry]
        simp
      _ = C.encoding.conjTranspose * (C.encoding * (W ⊗ₖ Z)) := by
        rw [Matrix.mul_assoc]
      _ = C.encoding.conjTranspose * C.encoding := by rw [← hencoded']
      _ = 1 := C.isometry
  have hZright : Z * Z.conjTranspose = 1 := hZ.2
  have hTensor : W ⊗ₖ (1 : Operator (Fin g)) =
      (1 : Operator (Fin K)) ⊗ₖ Z.conjTranspose := by
    calc
      W ⊗ₖ (1 : Operator (Fin g)) =
          (W * (1 : Operator (Fin K))) ⊗ₖ (Z * Z.conjTranspose) := by
            rw [mul_one, hZright]
      _ = (W ⊗ₖ Z) * ((1 : Operator (Fin K)) ⊗ₖ Z.conjTranspose) :=
        Matrix.mul_kronecker_mul W (1 : Operator (Fin K)) Z Z.conjTranspose
      _ = (1 : Operator (Fin K)) ⊗ₖ Z.conjTranspose := by rw [hT, one_mul]
  have hzero : (1 : Operator (Fin K)) ⊗ₖ (0 : Operator (Fin g)) = 0 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.kronecker_apply]
  have hscalar : IsScalar W := by
    apply scalarity_of_tensor_generator W (0 : Operator (Fin g)) Z.conjTranspose
    rw [hzero, add_zero]
    exact hTensor
  exact projectivelyEquivalent_one_of_unitary_scalar hW hscalar

/--
Depth zero is an actual proved specialization of Theorem 1's logical-image
claim. No distance assumption is needed for this specialization.
-/
theorem depth_zero_logicalImage_finite
    {n K g : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g) (q : ℕ) :
    (logicalImage C q 0).Finite := by
  classical
  refine (Set.finite_singleton (projectiveClass (1 : Operator (Fin K)))).subset ?_
  intro a ha
  obtain ⟨c, W, himpl, hclass⟩ := ha
  have himpl0 : Implements C 1 W := by
    simpa only [circuitEval_depth_zero] using himpl
  have hp : ProjectivelyEquivalent W 1 :=
    identity_implements_projective_identity C hK hg W himpl0
  have hq : projectiveClass W = projectiveClass (1 : Operator (Fin K)) :=
    Quotient.sound hp
  exact Set.mem_singleton_iff.mpr (hclass.symm.trans hq)

/-- A real call at the manuscript's original distance-assumption scope. -/
example (n K g d q : ℕ) (dim : Fin n → ℕ)
    (_hn : 1 ≤ n) (hK : 2 ≤ K) (hg : 1 ≤ g) (_hd : 2 ≤ d)
    (C : Code n dim K g) (_hdetect : DetectsBelow C d) :
    (logicalImage C q 0).Finite := by
  exact depth_zero_logicalImage_finite C hK hg q

end Manuscript
end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_DepthZero

/- PauliTensor -/
section Merged_PauliTensor
/-!
# Concrete tensor matrices and Pauli strings

The tensor-entry definition uses the manuscript's full computational basis.
No qubit disappears when a factor is an identity. Hermitian and involution
claims below are restricted to unphased strings; arbitrary Pauli phases are
handled separately for unitarity and commutation.
-/

noncomputable section

namespace CriticalDepth

open Matrix
open scoped BigOperators

def tensorEntries {I : Type*} [Fintype I] {R : Type*} [CommMonoid R]
    {α β : I → Type*} (A : ∀ i, Matrix (α i) (β i) R) :
    Matrix ((i : I) → α i) ((i : I) → β i) R :=
  fun x y => ∏ i, A i (x i) (y i)

theorem tensorEntries_mul
    {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [CommSemiring R]
    {α β γ : I → Type*} [∀ i, Fintype (β i)]
    (A : ∀ i, Matrix (α i) (β i) R) (B : ∀ i, Matrix (β i) (γ i) R) :
    tensorEntries (fun i => A i * B i) = tensorEntries A * tensorEntries B := by
  classical
  ext x z
  simp only [tensorEntries, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem tensorEntries_one
    {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [CommSemiring R]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    tensorEntries (fun i => (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [tensorEntries]
  · have hex : ∃ i, x i ≠ y i := by
      by_contra hn
      apply hxy
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j, (1 : Matrix (α j) (α j) R) (x j) (y j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.one_apply, hi]
    simpa [tensorEntries, Matrix.one_apply, hxy] using hzero

theorem tensorEntries_smul
    {I : Type*} [Fintype I] {R : Type*} [CommSemiring R]
    {α β : I → Type*} (z : I → R) (A : ∀ i, Matrix (α i) (β i) R) :
    tensorEntries (fun i => z i • A i) = (∏ i, z i) • tensorEntries A := by
  ext x y
  simp [tensorEntries, Finset.prod_mul_distrib, smul_eq_mul]

theorem tensorEntries_conjTranspose
    {I : Type*} [Fintype I] {α β : I → Type*}
    (A : ∀ i, Matrix (α i) (β i) ℂ) :
    tensorEntries (fun i => (A i).conjTranspose) = (tensorEntries A).conjTranspose := by
  ext x y
  simp [tensorEntries, Matrix.conjTranspose_apply]

theorem unitary_smul_of_phase
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (U : Operator ι) (hz : star z * z = 1) (hU : IsUnitary U) :
    IsUnitary (z • U) := by
  have hz' : z * star z = 1 := by simpa [mul_comm] using hz
  constructor
  · simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hU.1]
    change (z * star z) • (1 : Operator ι) = 1
    rw [hz', one_smul]
  · simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hU.2]
    change (star z * z) • (1 : Operator ι) = 1
    rw [hz, one_smul]

theorem i_pow_unit_modulus (r : ℕ) :
    star (Complex.I ^ r) * Complex.I ^ r = 1 := by
  rw [star_pow, ← mul_pow]
  simp

theorem prod_signs_eq_one_or_neg_one
    {I : Type*} [Fintype I] (s : I → ℂ) (h : ∀ i, s i = 1 ∨ s i = -1) :
    (∏ i, s i) = 1 ∨ (∏ i, s i) = -1 := by
  classical
  have haux : ∀ t : Finset I,
      (∀ i ∈ t, s i = 1 ∨ s i = -1) → t.prod s = 1 ∨ t.prod s = -1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        intro ht
        have hsign := ht a (by simp)
        have htail := ih (fun i hi => ht i (by simp [hi]))
        simp only [Finset.prod_insert ha]
        rcases hsign with hs | hs <;> rcases htail with hh | hh <;> simp [hs, hh]
  exact haux Finset.univ (fun i _ => h i)

namespace Manuscript

theorem singlePauli_selfAdjoint (p : SinglePauli) : p.matrix.conjTranspose = p.matrix := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [SinglePauli.matrix, Matrix.conjTranspose_apply]

theorem singlePauli_sq (p : SinglePauli) : p.matrix * p.matrix = 1 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [SinglePauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem singlePauli_isUnitary (p : SinglePauli) : IsUnitary p.matrix := by
  constructor
  · change p.matrix.conjTranspose * p.matrix = 1
    rw [singlePauli_selfAdjoint, singlePauli_sq]
  · change p.matrix * p.matrix.conjTranspose = 1
    rw [singlePauli_selfAdjoint, singlePauli_sq]

def SinglePauli.commutationSign (p q : SinglePauli) : ℂ :=
  if p = .I ∨ q = .I ∨ p = q then 1 else -1

theorem singlePauli_commutationSign_eq_one_or_neg_one (p q : SinglePauli) :
    p.commutationSign q = 1 ∨ p.commutationSign q = -1 := by
  unfold SinglePauli.commutationSign
  split_ifs <;> simp

theorem singlePauli_commutation (p q : SinglePauli) :
    p.matrix * q.matrix = p.commutationSign q • (q.matrix * p.matrix) := by
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [SinglePauli.matrix, SinglePauli.commutationSign, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

theorem pauliMatrix_zero_eq_tensorEntries {n : ℕ} (p : Fin n → SinglePauli) :
    pauliMatrix (0 : Fin 4) p = tensorEntries (fun i => (p i).matrix) := by
  ext x y
  simp [pauliMatrix, tensorEntries]

theorem unphased_pauliMatrix_selfAdjoint {n : ℕ} (p : Fin n → SinglePauli) :
    (pauliMatrix (0 : Fin 4) p).conjTranspose = pauliMatrix (0 : Fin 4) p := by
  simp only [pauliMatrix_zero_eq_tensorEntries]
  rw [← tensorEntries_conjTranspose]
  simp only [singlePauli_selfAdjoint]

theorem unphased_pauliMatrix_sq {n : ℕ} (p : Fin n → SinglePauli) :
    pauliMatrix (0 : Fin 4) p * pauliMatrix (0 : Fin 4) p = 1 := by
  simp only [pauliMatrix_zero_eq_tensorEntries]
  rw [← tensorEntries_mul]
  simp only [singlePauli_sq, tensorEntries_one]

theorem unphased_pauliMatrix_isUnitary {n : ℕ} (p : Fin n → SinglePauli) :
    IsUnitary (pauliMatrix (0 : Fin 4) p) := by
  constructor
  · change (pauliMatrix (0 : Fin 4) p).conjTranspose * pauliMatrix (0 : Fin 4) p = 1
    rw [unphased_pauliMatrix_selfAdjoint, unphased_pauliMatrix_sq]
  · change pauliMatrix (0 : Fin 4) p * (pauliMatrix (0 : Fin 4) p).conjTranspose = 1
    rw [unphased_pauliMatrix_selfAdjoint, unphased_pauliMatrix_sq]

theorem pauliMatrix_eq_phase_smul {n : ℕ} (phase : Fin 4) (p : Fin n → SinglePauli) :
    pauliMatrix phase p = (Complex.I ^ phase.val) • pauliMatrix (0 : Fin 4) p := by
  ext x y
  simp [pauliMatrix, smul_eq_mul]

theorem pauliMatrix_isUnitary {n : ℕ} (phase : Fin 4) (p : Fin n → SinglePauli) :
    IsUnitary (pauliMatrix phase p) := by
  rw [pauliMatrix_eq_phase_smul phase p]
  exact unitary_smul_of_phase (Complex.I ^ phase.val) (pauliMatrix (0 : Fin 4) p)
    (i_pow_unit_modulus phase.val) (unphased_pauliMatrix_isUnitary p)

theorem unphased_pauliMatrix_commutation {n : ℕ} (p q : Fin n → SinglePauli) :
    pauliMatrix (0 : Fin 4) p * pauliMatrix (0 : Fin 4) q =
      (∏ i, (p i).commutationSign (q i)) •
        (pauliMatrix (0 : Fin 4) q * pauliMatrix (0 : Fin 4) p) := by
  simp only [pauliMatrix_zero_eq_tensorEntries]
  calc
    tensorEntries (fun i => (p i).matrix) * tensorEntries (fun i => (q i).matrix) =
        tensorEntries (fun i => (p i).matrix * (q i).matrix) :=
      (tensorEntries_mul (fun i => (p i).matrix) (fun i => (q i).matrix)).symm
    _ = tensorEntries (fun i => (p i).commutationSign (q i) •
        ((q i).matrix * (p i).matrix)) := by
      congr 1
      funext i
      exact singlePauli_commutation (p i) (q i)
    _ = (∏ i, (p i).commutationSign (q i)) •
        tensorEntries (fun i => (q i).matrix * (p i).matrix) :=
      tensorEntries_smul (fun i => (p i).commutationSign (q i))
        (fun i => (q i).matrix * (p i).matrix)
    _ = (∏ i, (p i).commutationSign (q i)) •
        (tensorEntries (fun i => (q i).matrix) * tensorEntries (fun i => (p i).matrix)) := by
      rw [tensorEntries_mul]

theorem pauliMatrix_commutation {n : ℕ} (a b : Fin 4) (p q : Fin n → SinglePauli) :
    pauliMatrix a p * pauliMatrix b q =
      (∏ i, (p i).commutationSign (q i)) • (pauliMatrix b q * pauliMatrix a p) := by
  calc
    pauliMatrix a p * pauliMatrix b q =
        ((Complex.I ^ a.val) * (Complex.I ^ b.val)) •
          (pauliMatrix (0 : Fin 4) p * pauliMatrix (0 : Fin 4) q) := by
      rw [pauliMatrix_eq_phase_smul a p, pauliMatrix_eq_phase_smul b q]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (Complex.I ^ b.val) (Complex.I ^ a.val)]
    _ = (((Complex.I ^ a.val) * (Complex.I ^ b.val)) *
        (∏ i, (p i).commutationSign (q i))) •
          (pauliMatrix (0 : Fin 4) q * pauliMatrix (0 : Fin 4) p) := by
      rw [unphased_pauliMatrix_commutation p q, smul_smul]
    _ = (∏ i, (p i).commutationSign (q i)) • (pauliMatrix b q * pauliMatrix a p) := by
      rw [pauliMatrix_eq_phase_smul b q, pauliMatrix_eq_phase_smul a p]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      ring

theorem pauliMatrix_commute_or_anticommute {n : ℕ}
    (a b : Fin 4) (p q : Fin n → SinglePauli) :
    pauliMatrix a p * pauliMatrix b q = pauliMatrix b q * pauliMatrix a p ∨
      pauliMatrix a p * pauliMatrix b q = -(pauliMatrix b q * pauliMatrix a p) := by
  have hs := prod_signs_eq_one_or_neg_one
    (fun i => (p i).commutationSign (q i))
    (fun i => singlePauli_commutationSign_eq_one_or_neg_one (p i) (q i))
  rcases hs with hs | hs
  · left
    simpa only [hs, one_smul] using pauliMatrix_commutation a b p q
  · right
    simpa only [hs, neg_one_smul] using pauliMatrix_commutation a b p q

end Manuscript
end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_PauliTensor

/- ProjectiveTopology -/
section Merged_ProjectiveTopology
/-!
# The actual projective unitary space and non-density

The carrier is the quotient of genuine unitary matrices by one global phase,
with the standard quotient topology inherited from the matrix topology.
Closed fibers of the continuous conjugation-coordinate map prove the T1
property. Infinitude is witnessed by genuine unitary rational rotations.
No nonunitary matrix or zero matrix is used to establish non-density.
-/

noncomputable section

namespace CriticalDepth

open Matrix

universe u

abbrev UnitaryOperator (ι : Type u) [Fintype ι] [DecidableEq ι] :=
  {U : Operator ι // IsUnitary U}

def unitaryPhaseSetoid (ι : Type u) [Fintype ι] [DecidableEq ι] :
    Setoid (UnitaryOperator ι) where
  r U V := ProjectivelyEquivalent U.val V.val
  iseqv := ⟨fun U => projectivelyEquivalent_refl U.val,
    fun h => projectivelyEquivalent_symm h,
    fun h₁ h₂ => projectivelyEquivalent_trans h₁ h₂⟩

/-- Genuine projective unitaries, equipped with the usual quotient topology. -/
abbrev ProjectiveUnitary (ι : Type u) [Fintype ι] [DecidableEq ι] :=
  Quotient (unitaryPhaseSetoid ι)

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

def unitaryProjectiveClass (U : UnitaryOperator ι) : ProjectiveUnitary ι :=
  Quotient.mk (unitaryPhaseSetoid ι) U

/-- Forget unitarity while retaining exactly the same global-phase class. -/
def projectiveUnitaryToOperator (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ProjectiveUnitary ι → ProjectiveOperator ι :=
  Quotient.lift (fun U : UnitaryOperator ι => projectiveClass U.val)
    (fun _ _ h => Quotient.sound h)

@[simp] theorem projectiveUnitaryToOperator_mk (U : UnitaryOperator ι) :
    projectiveUnitaryToOperator ι (unitaryProjectiveClass U) = projectiveClass U.val := rfl

theorem projectiveUnitaryToOperator_injective :
    Function.Injective (projectiveUnitaryToOperator ι) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro U V h
  change projectiveClass U.val = projectiveClass V.val at h
  have hphase :=
    @Quotient.exact (Operator ι) (projectiveSetoid ι) U.val V.val h
  exact @Quotient.sound (UnitaryOperator ι) (unitaryPhaseSetoid ι) U V hphase

theorem continuous_conjugationCoordinates :
    Continuous (conjugationCoordinates : Operator ι → Operator (ι × ι)) := by
  unfold conjugationCoordinates
  fun_prop

theorem continuous_unitaryConjugationCoordinates :
    Continuous (fun U : UnitaryOperator ι => conjugationCoordinates U.val) :=
  continuous_conjugationCoordinates.comp continuous_subtype_val

theorem isClosed_unitary_phase_fiber [Nonempty ι] (U : UnitaryOperator ι) :
    IsClosed {V : UnitaryOperator ι | ProjectivelyEquivalent V.val U.val} := by
  have heq : {V : UnitaryOperator ι | ProjectivelyEquivalent V.val U.val} =
      (fun V : UnitaryOperator ι => conjugationCoordinates V.val) ⁻¹'
        {conjugationCoordinates U.val} := by
    ext V
    change ProjectivelyEquivalent V.val U.val ↔
      conjugationCoordinates V.val = conjugationCoordinates U.val
    exact (unitary_conjugationCoordinates_eq_iff_projectivelyEquivalent
      V.val U.val V.property U.property).symm
  rw [heq]
  exact isClosed_singleton.preimage continuous_unitaryConjugationCoordinates

theorem unitaryProjectiveClass_singleton_preimage (U : UnitaryOperator ι) :
    unitaryProjectiveClass ⁻¹' {unitaryProjectiveClass U} =
      {V : UnitaryOperator ι | ProjectivelyEquivalent V.val U.val} := by
  ext V
  change unitaryProjectiveClass V = unitaryProjectiveClass U ↔
    ProjectivelyEquivalent V.val U.val
  constructor
  · intro h
    exact @Quotient.exact (UnitaryOperator ι) (unitaryPhaseSetoid ι) V U h
  · intro h
    exact @Quotient.sound (UnitaryOperator ι) (unitaryPhaseSetoid ι) V U h

/-- Projective unitary singletons are closed because their quotient
preimages are closed conjugation-coordinate fibers. -/
instance projectiveUnitaryT1Space [Nonempty ι] : T1Space (ProjectiveUnitary ι) where
  t1 q := by
    refine Quotient.inductionOn q ?_
    intro U
    letI : Setoid (UnitaryOperator ι) := unitaryPhaseSetoid ι
    have hquot : Topology.IsQuotientMap
        (Quotient.mk' : UnitaryOperator ι → ProjectiveUnitary ι) :=
      isQuotientMap_quotient_mk'
    apply ((Topology.isQuotientMap_iff_isClosed.mp hquot).2
      ({unitaryProjectiveClass U} : Set (ProjectiveUnitary ι))).mpr
    change IsClosed (unitaryProjectiveClass ⁻¹' {unitaryProjectiveClass U})
    rw [unitaryProjectiveClass_singleton_preimage]
    exact isClosed_unitary_phase_fiber U

def signInvolution (K : ℕ) : Operator (Fin K) :=
  fun i j => if i = j then (if i.val = 0 then 1 else -1) else 0

theorem signInvolution_selfAdjoint (K : ℕ) : star (signInvolution K) = signInvolution K := by
  classical
  ext i j
  change star (signInvolution K j i) = signInvolution K i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val = 0 <;> simp [signInvolution, hi]
  · simp [signInvolution, hij, Ne.symm hij]

theorem signInvolution_sq (K : ℕ) : signInvolution K * signInvolution K = 1 := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val = 0 <;>
      simp [signInvolution, Matrix.mul_apply, Matrix.one_apply, hi]
  · simp [signInvolution, Matrix.mul_apply, Matrix.one_apply, hij]

theorem signInvolution_not_isScalar (K : ℕ) (hK : 2 ≤ K) : ¬ IsScalar (signInvolution K) := by
  intro h
  obtain ⟨z, hz⟩ := h
  let i₀ : Fin K := ⟨0, by omega⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  have h₀ : (1 : ℂ) = z := by
    have heq := congrArg (fun A : Operator (Fin K) => A i₀ i₀) hz
    simpa [signInvolution, i₀] using heq
  have h₁ : (-1 : ℂ) = z := by
    have heq := congrArg (fun A : Operator (Fin K) => A i₁ i₁) hz
    simpa [signInvolution, i₁] using heq
  have hbad : (1 : ℂ) = -1 := h₀.trans h₁.symm
  norm_num at hbad

def rationalRotationUnitary (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) (r : ℕ) : UnitaryOperator ι :=
  ⟨rationalRotation P r, rationalRotation_isUnitary hself hsq r⟩

theorem rationalRotation_projectiveUnitary_injective
    (P : Operator ι) (hself : star P = P) (hsq : P * P = 1) (hP : ¬ IsScalar P) :
    Function.Injective (fun r : ℕ =>
      unitaryProjectiveClass (rationalRotationUnitary P hself hsq r)) := by
  intro r s hrs
  have heq := congrArg (projectiveUnitaryToOperator ι) hrs
  change projectiveClass (rationalRotation P r) =
    projectiveClass (rationalRotation P s) at heq
  exact rationalRotation_classes_injective hP heq

/-- Infinitude is witnessed inside the unitary carrier itself. -/
theorem projectiveUnitary_infinite (K : ℕ) (hK : 2 ≤ K) :
    Infinite (ProjectiveUnitary (Fin K)) := by
  exact Infinite.of_injective _
    (rationalRotation_projectiveUnitary_injective (signInvolution K)
      (signInvolution_selfAdjoint K) (signInvolution_sq K)
      (signInvolution_not_isScalar K hK))

theorem finite_projectiveUnitary_preimage
    (S : Set (ProjectiveOperator ι)) (hS : S.Finite) :
    (projectiveUnitaryToOperator ι ⁻¹' S).Finite :=
  Set.Finite.preimage (projectiveUnitaryToOperator_injective (ι := ι)).injOn hS

/-- A finite projective image is not dense in the actual projective unitary
space in dimension at least two. -/
theorem finite_projectiveImage_not_dense_in_projectiveUnitary
    (K : ℕ) (hK : 2 ≤ K) (S : Set (ProjectiveOperator (Fin K))) (hS : S.Finite) :
    ¬ Dense (projectiveUnitaryToOperator (Fin K) ⁻¹' S) := by
  letI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  letI : Infinite (ProjectiveUnitary (Fin K)) := projectiveUnitary_infinite K hK
  have hfinite := finite_projectiveUnitary_preimage S hS
  intro hdense
  have heq : projectiveUnitaryToOperator (Fin K) ⁻¹' S = Set.univ :=
    hfinite.isClosed.closure_eq.symm.trans hdense.closure_eq
  have huniv : (Set.univ : Set (ProjectiveUnitary (Fin K))).Finite := by
    rw [← heq]
    exact hfinite
  exact Set.infinite_univ huniv

namespace Manuscript

/-- Every logical action in the manuscript's image has a genuinely unitary
representative, hence belongs to the image of the projective unitary carrier. -/
theorem logicalImage_subset_projectiveUnitary_range
    {n ℓ g q h : ℕ} {dim : Fin n → ℕ} (C : Code n dim ℓ g) :
    logicalImage C q h ⊆ Set.range (projectiveUnitaryToOperator (Fin ℓ)) := by
  rintro a ⟨c, W, hW, rfl⟩
  exact ⟨unitaryProjectiveClass ⟨W, hW.1⟩, rfl⟩

/-- The non-density corollary of Theorem 1, expressed in the quotient of
unitaries rather than in the quotient of all matrices. -/
theorem logicalImage_not_dense_in_projectiveUnitary
    {n ℓ g q h : ℕ} {dim : Fin n → ℕ}
    (C : Code n dim ℓ g) (hℓ : 2 ≤ ℓ) (hfinite : (logicalImage C q h).Finite) :
    ¬ Dense (projectiveUnitaryToOperator (Fin ℓ) ⁻¹' logicalImage C q h) :=
  finite_projectiveImage_not_dense_in_projectiveUnitary ℓ hℓ _ hfinite

end Manuscript

end CriticalDepth
end -- explicit closure of the original file-level noncomputable section
end Merged_ProjectiveTopology

/- RotationExamples -/
section Merged_RotationExamples
namespace CriticalDepth.Examples

def pauliZ : Operator (Fin 2) := !![1, 0; 0, -1]

theorem pauliZ_selfAdjoint : star pauliZ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_not_isScalar : ¬ IsScalar pauliZ := by
  rintro ⟨z, hz⟩
  have h0 := congrArg (fun A : Operator (Fin 2) => A 0 0) hz
  have h1 := congrArg (fun A : Operator (Fin 2) => A 1 1) hz
  simp [pauliZ] at h0 h1
  have : (1 : ℂ) = -1 := h0.trans h1.symm
  norm_num at this

/-- A real call supplying all hypotheses to the general family theorem. -/
example : Continuous (rotation pauliZ) ∧
    rotation pauliZ 0 = 1 ∧
    (∀ s t : ℝ, rotation pauliZ (s + t) = rotation pauliZ s * rotation pauliZ t) ∧
    (∀ t : ℝ, IsUnitary (rotation pauliZ t)) ∧
    ¬ ProjectivelyEquivalent (rotation pauliZ (Real.pi / 2)) 1 := by
  exact rotation_one_parameter_family pauliZ_selfAdjoint pauliZ_sq pauliZ_not_isScalar

example : IsUnitary (rotation pauliZ (3 / 7)) := by
  exact rotation_isUnitary pauliZ_selfAdjoint pauliZ_sq (3 / 7)

example (r : ℕ) : IsUnitary (rationalRotation pauliZ r) := by
  exact rationalRotation_isUnitary pauliZ_selfAdjoint pauliZ_sq r

example : Set.Infinite
    (Set.range (fun r : ℕ => projectiveClass (rationalRotation pauliZ r))) := by
  exact rationalRotation_classes_infinite pauliZ_not_isScalar

end CriticalDepth.Examples
end Merged_RotationExamples

/- ScalarConstants -/
section Merged_ScalarConstants
/-!
# Scalar values of derivation constants

An algebraic element of a field extension of an algebraically closed field
comes from the base field. Combined with the differential-constants
criterion, this identifies the scalar value of a coordinate annihilated
by every base-linear derivation.
-/

namespace CriticalDepth

open Polynomial

universe u v w

variable (F : Type u) (K : Type v)
variable [Field F] [IsAlgClosed F] [Field K] [Algebra F K]

/-- An individual algebraic element over an algebraically closed field
is the image of a scalar from that field. No algebraicity assumption on
the whole ambient extension is imposed. -/
theorem exists_algebraMap_eq_of_isAlgebraic
    (a : K) (ha : IsAlgebraic F a) :
    ∃ c : F, algebraMap F K c = a := by
  have hi : IsIntegral F a := ha.isIntegral
  refine ⟨-(minpoly F a).coeff 0, ?_⟩
  have hq : (minpoly F a).leadingCoeff = 1 := minpoly.monic hi
  have hdeg : (minpoly F a).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hi)
  have hroot : aeval a (minpoly F a) = 0 := minpoly.aeval F a
  rw [eq_X_add_C_of_degree_eq_one hdeg, hq, C_1, one_mul,
    aeval_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at hroot
  simpa only [map_neg] using hroot.symm

/-- In a characteristic-zero extension of an algebraically closed field,
an element annihilated by every base-linear derivation is a base scalar. -/
theorem exists_algebraMap_eq_of_forall_derivation_eq_zero
    [CharZero K] (a : K)
    (h : ∀ d : Derivation F K K, d a = 0) :
    ∃ c : F, algebraMap F K c = a :=
  exists_algebraMap_eq_of_isAlgebraic F K a
    (isAlgebraic_of_forall_derivation_eq_zero F K a h)

/-- A scalar value after an algebra homomorphism gives a scalar congruence
modulo its kernel. This applies in particular to the map from a coordinate
algebra to the fraction field of a prime quotient. -/
theorem exists_scalar_mod_kernel_of_forall_derivation_eq_zero
    [CharZero K] (R : Type w) [CommRing R] [Algebra F R]
    (φ : R →ₐ[F] K) (r : R)
    (h : ∀ d : Derivation F K K, d (φ r) = 0) :
    ∃ c : F, r - algebraMap F R c ∈ RingHom.ker φ.toRingHom := by
  obtain ⟨c, hc⟩ :=
    exists_algebraMap_eq_of_forall_derivation_eq_zero F K (φ r) h
  refine ⟨c, ?_⟩
  change φ (r - algebraMap F R c) = 0
  rw [map_sub, φ.commutes, hc, sub_self]

end CriticalDepth
end Merged_ScalarConstants

/- Support -/
section Merged_Support
/-!
# Tensor-local support on the full physical register

These lemmas use the manuscript's concrete matrix embedding. No support-growth
law is assumed. In particular, local operators retain the identity on every
site outside the declared support.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Kronecker

variable {n : ℕ} {dim : Fin n → ℕ}

@[simp] theorem localEmbed_zero (S : Finset (Fin n)) :
    localEmbed S (0 : Operator (LocalBasis dim S)) = 0 := by
  classical
  ext x y
  by_cases h : ∀ i, i ∉ S → x i = y i <;> simp [localEmbed, h]

theorem localEmbed_add (S : Finset (Fin n)) (A B : Operator (LocalBasis dim S)) :
    localEmbed S (A + B) = localEmbed S A + localEmbed S B := by
  classical
  ext x y
  by_cases h : ∀ i, i ∉ S → x i = y i
  · simp only [localEmbed, if_pos h, Matrix.add_apply]
  · simp only [localEmbed, if_neg h, Matrix.add_apply, zero_add]

theorem localEmbed_smul (S : Finset (Fin n)) (z : ℂ)
    (A : Operator (LocalBasis dim S)) :
    localEmbed S (z • A) = z • localEmbed S A := by
  classical
  ext x y
  by_cases h : ∀ i, i ∉ S → x i = y i <;> simp [localEmbed, h]

theorem localEmbed_neg (S : Finset (Fin n)) (A : Operator (LocalBasis dim S)) :
    localEmbed S (-A) = -localEmbed S A := by
  simpa only [neg_one_smul] using localEmbed_smul S (-1 : ℂ) A

theorem localEmbed_sub (S : Finset (Fin n)) (A B : Operator (LocalBasis dim S)) :
    localEmbed S (A - B) = localEmbed S A - localEmbed S B := by
  rw [sub_eq_add_neg, localEmbed_add, localEmbed_neg, sub_eq_add_neg]

def localEmbedLinearMap (S : Finset (Fin n)) :
    Operator (LocalBasis dim S) →ₗ[ℂ] Operator (PhysicalBasis n dim) where
  toFun := localEmbed S
  map_add' := localEmbed_add S
  map_smul' := localEmbed_smul S

@[simp] theorem localEmbed_one (S : Finset (Fin n)) :
    localEmbed S (1 : Operator (LocalBasis dim S)) = 1 := by
  classical
  ext x y
  by_cases hout : ∀ i, i ∉ S → x i = y i
  · by_cases hin : (fun i : S => x i.1) = (fun i : S => y i.1)
    · have hxy : x = y := by
        funext i
        by_cases hi : i ∈ S
        · exact congrFun hin ⟨i, hi⟩
        · exact hout i hi
      subst y
      simp [localEmbed]
    · have hxy : x ≠ y := by
        intro hxy
        apply hin
        rw [hxy]
      simp [localEmbed, hout, Matrix.one_apply, hin, hxy]
  · have hxy : x ≠ y := by
      intro hxy
      apply hout
      intro i hi
      rw [hxy]
    simp [localEmbed, hout, Matrix.one_apply, hxy]

theorem localEmbed_conjTranspose (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) :
    localEmbed S A.conjTranspose = (localEmbed S A).conjTranspose := by
  classical
  ext x y
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · have hyx : ∀ i, i ∉ S → y i = x i := fun i hi => (hxy i hi).symm
    simp only [Matrix.conjTranspose_apply, localEmbed, if_pos hxy, if_pos hyx]
  · have hyx : ¬ ∀ i, i ∉ S → y i = x i := by
      intro h
      apply hxy
      exact fun i hi => (h i hi).symm
    simp only [Matrix.conjTranspose_apply, localEmbed, if_neg hxy, if_neg hyx, star_zero]

theorem supportedOn_zero (S : Finset (Fin n)) :
    SupportedOn (0 : Operator (PhysicalBasis n dim)) S := by
  exact ⟨0, (localEmbed_zero S).symm⟩

theorem supportedOn_one (S : Finset (Fin n)) :
    SupportedOn (1 : Operator (PhysicalBasis n dim)) S := by
  exact ⟨1, (localEmbed_one S).symm⟩

theorem SupportedOn.add {O P : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) (hP : SupportedOn P S) :
    SupportedOn (O + P) S := by
  obtain ⟨A, rfl⟩ := hO
  obtain ⟨B, rfl⟩ := hP
  exact ⟨A + B, (localEmbed_add S A B).symm⟩

theorem SupportedOn.smul {O : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) (z : ℂ) :
    SupportedOn (z • O) S := by
  obtain ⟨A, rfl⟩ := hO
  exact ⟨z • A, (localEmbed_smul S z A).symm⟩

theorem SupportedOn.neg {O : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) : SupportedOn (-O) S := by
  obtain ⟨A, rfl⟩ := hO
  exact ⟨-A, (localEmbed_neg S A).symm⟩

theorem SupportedOn.sub {O P : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) (hP : SupportedOn P S) :
    SupportedOn (O - P) S := by
  rw [sub_eq_add_neg]
  exact hO.add hP.neg

theorem SupportedOn.conjTranspose {O : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) :
    SupportedOn O.conjTranspose S := by
  obtain ⟨A, rfl⟩ := hO
  exact ⟨A.conjTranspose, (localEmbed_conjTranspose S A).symm⟩

theorem SupportedOn.affine {O : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) (a b : ℂ) :
    SupportedOn (CriticalDepth.affine O a b) S := by
  exact ((supportedOn_one S).smul a).add (hO.smul b)

theorem supportedOn_univ (O : Operator (PhysicalBasis n dim)) :
    SupportedOn O Finset.univ := by
  classical
  refine ⟨fun x y => O (fun i => x ⟨i, Finset.mem_univ i⟩)
    (fun i => y ⟨i, Finset.mem_univ i⟩), ?_⟩
  ext x y
  simp [localEmbed]

/-- Extend a local matrix to a larger local register by complementary identity. -/
def localInflate (S T : Finset (Fin n)) (hST : S ⊆ T)
    (A : Operator (LocalBasis dim S)) : Operator (LocalBasis dim T) := by
  classical
  exact fun x y =>
    if ∀ i : T, i.1 ∉ S → x i = y i then
      A (fun i => x ⟨i.1, hST i.2⟩) (fun i => y ⟨i.1, hST i.2⟩)
    else 0

theorem localEmbed_localInflate (S T : Finset (Fin n)) (hST : S ⊆ T)
    (A : Operator (LocalBasis dim S)) :
    localEmbed T (localInflate S T hST A) = localEmbed S A := by
  classical
  ext x y
  by_cases hS : ∀ i, i ∉ S → x i = y i
  · have hT : ∀ i, i ∉ T → x i = y i := by
      intro i hi
      apply hS i
      exact fun hiS => hi (hST hiS)
    have hin : ∀ i : T, i.1 ∉ S → x i.1 = y i.1 := by
      intro i hi
      exact hS i.1 hi
    unfold localEmbed localInflate
    rw [if_pos hT, if_pos hin, if_pos hS]
  · by_cases hT : ∀ i, i ∉ T → x i = y i
    · have hin : ¬ ∀ i : T, i.1 ∉ S → x i.1 = y i.1 := by
        intro h
        apply hS
        intro i hiS
        by_cases hiT : i ∈ T
        · exact h ⟨i, hiT⟩ hiS
        · exact hT i hiT
      unfold localEmbed localInflate
      rw [if_pos hT, if_neg hin, if_neg hS]
    · unfold localEmbed
      rw [if_neg hT, if_neg hS]

theorem SupportedOn.mono {O : Operator (PhysicalBasis n dim)}
    {S T : Finset (Fin n)} (hO : SupportedOn O S) (hST : S ⊆ T) :
    SupportedOn O T := by
  obtain ⟨A, hA⟩ := hO
  exact ⟨localInflate S T hST A, hA.trans (localEmbed_localInflate S T hST A).symm⟩

/-- Split the unchanged physical tensor basis into supported and complementary sites. -/
def basisSplit (S : Finset (Fin n)) :
    PhysicalBasis n dim ≃ LocalBasis dim S × LocalBasis dim Sᶜ := by
  classical
  exact
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩
        else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := by
        intro x
        funext i
        by_cases hi : i ∈ S <;> simp [hi]
      right_inv := by
        intro p
        apply Prod.ext
        · funext i
          simp [i.2]
        · funext i
          have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
          simp [hi] }

/-- The explicit embedding is exactly `A ⊗ I` under the physical-basis split. -/
theorem reindex_localEmbed (S : Finset (Fin n)) (A : Operator (LocalBasis dim S)) :
    Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed S A) =
      A ⊗ₖ (1 : Operator (LocalBasis dim Sᶜ)) := by
  classical
  ext p r
  change localEmbed S A ((basisSplit S).symm p) ((basisSplit S).symm r) =
    A p.1 r.1 * (1 : Operator (LocalBasis dim Sᶜ)) p.2 r.2
  have hp : (fun i : S => ((basisSplit S).symm p) i.1) = p.1 := by
    funext i
    simp [basisSplit, i.2]
  have hr : (fun i : S => ((basisSplit S).symm r) i.1) = r.1 := by
    funext i
    simp [basisSplit, i.2]
  have hout : (∀ i, i ∉ S → (basisSplit S).symm p i = (basisSplit S).symm r i) ↔
      p.2 = r.2 := by
    constructor
    · intro h
      funext i
      have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
      simpa [basisSplit, hi] using h i.1 hi
    · intro h i hi
      have he := congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
      simpa [basisSplit, hi] using he
  by_cases hpr : p.2 = r.2 <;>
    simp [localEmbed, hout, hp, hr, Matrix.one_apply, hpr]

theorem localEmbed_mul (S : Finset (Fin n)) (A B : Operator (LocalBasis dim S)) :
    localEmbed S (A * B) = localEmbed S A * localEmbed S B := by
  classical
  apply (Matrix.reindexRingEquiv ℂ (basisSplit S)).injective
  rw [(Matrix.reindexRingEquiv ℂ (basisSplit S)).map_mul]
  change Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed S (A * B)) =
    Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed S A) *
      Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed S B)
  rw [reindex_localEmbed, reindex_localEmbed, reindex_localEmbed]
  simpa only [one_mul] using
    (Matrix.mul_kronecker_mul A B (1 : Operator (LocalBasis dim Sᶜ))
      (1 : Operator (LocalBasis dim Sᶜ)))

theorem reindex_localEmbed_compl (S : Finset (Fin n))
    (B : Operator (LocalBasis dim Sᶜ)) :
    Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed Sᶜ B) =
      (1 : Operator (LocalBasis dim S)) ⊗ₖ B := by
  classical
  ext p r
  change localEmbed Sᶜ B ((basisSplit S).symm p) ((basisSplit S).symm r) =
    (1 : Operator (LocalBasis dim S)) p.1 r.1 * B p.2 r.2
  have hp : (fun i : ↥(Sᶜ) => ((basisSplit S).symm p) i.1) = p.2 := by
    funext i
    have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
    simp [basisSplit, hi]
  have hr : (fun i : ↥(Sᶜ) => ((basisSplit S).symm r) i.1) = r.2 := by
    funext i
    have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
    simp [basisSplit, hi]
  have hout : (∀ i, i ∉ Sᶜ → (basisSplit S).symm p i = (basisSplit S).symm r i) ↔
      p.1 = r.1 := by
    constructor
    · intro h
      funext i
      have hi : i.1 ∉ Sᶜ := by simpa using i.2
      simpa [basisSplit, i.2] using h i.1 hi
    · intro h i hi
      have hiS : i ∈ S := by simpa using hi
      have he := congrFun h ⟨i, hiS⟩
      simpa [basisSplit, hiS] using he
  unfold localEmbed
  by_cases hpr : p.1 = r.1
  · have hcond := hout.mpr hpr
    rw [if_pos hcond, hp, hr]
    simp [Matrix.one_apply, hpr]
  · have hcond : ¬ ∀ i, i ∉ Sᶜ →
        (basisSplit S).symm p i = (basisSplit S).symm r i := by
      intro h
      exact hpr (hout.mp h)
    rw [if_neg hcond]
    simp [Matrix.one_apply, hpr]

theorem localEmbed_commute_compl (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) (B : Operator (LocalBasis dim Sᶜ)) :
    Commute (localEmbed S A) (localEmbed Sᶜ B) := by
  classical
  change localEmbed S A * localEmbed Sᶜ B = localEmbed Sᶜ B * localEmbed S A
  apply (Matrix.reindexRingEquiv ℂ (basisSplit S)).injective
  rw [(Matrix.reindexRingEquiv ℂ (basisSplit S)).map_mul,
    (Matrix.reindexRingEquiv ℂ (basisSplit S)).map_mul]
  change Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed S A) *
      Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed Sᶜ B) =
    Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed Sᶜ B) *
      Matrix.reindex (basisSplit S) (basisSplit S) (localEmbed S A)
  simp only [reindex_localEmbed, reindex_localEmbed_compl]
  calc
    (A ⊗ₖ (1 : Operator (LocalBasis dim Sᶜ))) *
        ((1 : Operator (LocalBasis dim S)) ⊗ₖ B) =
        (A * 1) ⊗ₖ ((1 : Operator (LocalBasis dim Sᶜ)) * B) :=
      (Matrix.mul_kronecker_mul A 1 1 B).symm
    _ = ((1 : Operator (LocalBasis dim S)) * A) ⊗ₖ (B * 1) := by simp
    _ = ((1 : Operator (LocalBasis dim S)) ⊗ₖ B) *
        (A ⊗ₖ (1 : Operator (LocalBasis dim Sᶜ))) :=
      Matrix.mul_kronecker_mul 1 A B 1

theorem SupportedOn.mul_same {O P : Operator (PhysicalBasis n dim)}
    {S : Finset (Fin n)} (hO : SupportedOn O S) (hP : SupportedOn P S) :
    SupportedOn (O * P) S := by
  obtain ⟨A, rfl⟩ := hO
  obtain ⟨B, rfl⟩ := hP
  exact ⟨A * B, (localEmbed_mul S A B).symm⟩

/-- Products are supported on the union of their concrete tensor supports. -/
theorem SupportedOn.mul {O P : Operator (PhysicalBasis n dim)}
    {S T : Finset (Fin n)} (hO : SupportedOn O S) (hP : SupportedOn P T) :
    SupportedOn (O * P) (S ∪ T) := by
  exact (hO.mono Finset.subset_union_left).mul_same
    (hP.mono Finset.subset_union_right)

theorem SupportedOn.conjugate {O U : Operator (PhysicalBasis n dim)}
    {S T : Finset (Fin n)} (hO : SupportedOn O S) (hU : SupportedOn U T) :
    SupportedOn (U * O * U.conjTranspose) (S ∪ T) := by
  have hO' : SupportedOn O (S ∪ T) := hO.mono Finset.subset_union_left
  have hU' : SupportedOn U (S ∪ T) := hU.mono Finset.subset_union_right
  exact (hU'.mul_same hO').mul_same hU'.conjTranspose

/-- Tensor-local operators on disjoint site sets commute. -/
theorem SupportedOn.commute {O P : Operator (PhysicalBasis n dim)}
    {S T : Finset (Fin n)} (hO : SupportedOn O S) (hP : SupportedOn P T)
    (hST : Disjoint S T) : Commute O P := by
  classical
  have hTS : T ⊆ Sᶜ := by
    intro i hiT
    apply Finset.mem_compl.mpr
    intro hiS
    exact Finset.disjoint_left.mp hST hiS hiT
  obtain ⟨A, hA⟩ := hO
  obtain ⟨B, hB⟩ := hP.mono hTS
  rw [hA, hB]
  exact localEmbed_commute_compl S A B

theorem SupportedOn.conjugate_disjoint {O U : Operator (PhysicalBasis n dim)}
    {S T : Finset (Fin n)} (hO : SupportedOn O S) (hU : SupportedOn U T)
    (hST : Disjoint S T) (hunit : IsUnitary U) :
    U * O * U.conjTranspose = O := by
  have hc : O * U = U * O := hO.commute hU hST
  have hUU : U * U.conjTranspose = 1 := hunit.2
  rw [← hc, mul_assoc, hUU, mul_one]

theorem supportedOn_list_prod (gates : List (Operator (PhysicalBasis n dim)))
    (S : Finset (Fin n)) (h : ∀ A ∈ gates, SupportedOn A S) :
    SupportedOn gates.prod S := by
  revert h
  induction gates with
  | nil =>
      intro h
      simpa using supportedOn_one (dim := dim) S
  | cons A gates ih =>
      intro h
      have hA : SupportedOn A S := h A (by simp)
      have hg : ∀ B ∈ gates, SupportedOn B S := by
        intro B hB
        exact h B (by simp [hB])
      simpa using hA.mul_same (ih hg)

def Layer.supportUnion {q : ℕ} (L : Layer n dim q) : Finset (Fin n) :=
  Finset.univ.biUnion L.support

theorem Layer.eval_supportedOn {q : ℕ} (L : Layer n dim q) :
    SupportedOn L.eval L.supportUnion := by
  classical
  apply supportedOn_list_prod
  intro A hA
  have hA' : ∃ i, L.gate i = A := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hA
  obtain ⟨i, rfl⟩ := hA'
  apply (L.locality i).mono
  intro j hj
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hj⟩

def Layer.activeIndices {q : ℕ} (L : Layer n dim q) (S : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ¬ Disjoint (L.support i) S

/-- Sites already in the support, together with precisely the intersecting gates. -/
def Layer.lightCone {q : ℕ} (L : Layer n dim q) (S : Finset (Fin n)) :
    Finset (Fin n) := S ∪ (L.activeIndices S).biUnion L.support

theorem Layer.support_subset_lightCone_or_disjoint {q : ℕ} (L : Layer n dim q)
    (S : Finset (Fin n)) (i : Fin n) :
    L.support i ⊆ L.lightCone S ∨ Disjoint (L.support i) (L.lightCone S) := by
  classical
  by_cases hi : Disjoint (L.support i) S
  · right
    apply Finset.disjoint_left.mpr
    intro x hxi hx
    rcases Finset.mem_union.mp hx with hxS | hxA
    · exact Finset.disjoint_left.mp hi hxi hxS
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxA
      have hjact : ¬ Disjoint (L.support j) S := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := by
        intro hij
        subst j
        exact hjact hi
      exact Finset.disjoint_left.mp (L.disjoint i j hij) hxi hxj
  · left
    intro x hx
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_biUnion.mpr
    exact ⟨i, by simp [Layer.activeIndices, hi], hx⟩

private theorem supportedOn_conjugate_prod
    (gates : List (Operator (PhysicalBasis n dim))) (S : Finset (Fin n))
    (hstep : ∀ U ∈ gates, ∀ P : Operator (PhysicalBasis n dim), SupportedOn P S →
      SupportedOn (U * P * U.conjTranspose) S)
    (O : Operator (PhysicalBasis n dim)) (hO : SupportedOn O S) :
    SupportedOn (gates.prod * O * gates.prod.conjTranspose) S := by
  revert hstep
  induction gates with
  | nil =>
      intro hstep
      simpa using hO
  | cons U gates ih =>
      intro hstep
      have hg : ∀ V ∈ gates, ∀ P : Operator (PhysicalBasis n dim), SupportedOn P S →
          SupportedOn (V * P * V.conjTranspose) S := by
        intro V hV P hP
        exact hstep V (by simp [hV]) P hP
      have hinner := ih hg
      have houter := hstep U (by simp) _ hinner
      simpa only [List.prod_cons, Matrix.conjTranspose_mul, mul_assoc] using houter

/-- The exact matrix light-cone law, proved by tensor commutation and cancellation. -/
theorem Layer.conjugate_supportedOn {q : ℕ} (L : Layer n dim q)
    (S : Finset (Fin n)) {O : Operator (PhysicalBasis n dim)} (hO : SupportedOn O S) :
    SupportedOn (L.eval * O * L.eval.conjTranspose) (L.lightCone S) := by
  classical
  change SupportedOn (((List.ofFn L.gate).reverse).prod * O *
    (((List.ofFn L.gate).reverse).prod).conjTranspose) (L.lightCone S)
  apply supportedOn_conjugate_prod ((List.ofFn L.gate).reverse) (L.lightCone S)
    ?_ O (hO.mono Finset.subset_union_left)
  intro U hU P hP
  have hU' : ∃ i, L.gate i = U := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hU
  obtain ⟨i, rfl⟩ := hU'
  rcases L.support_subset_lightCone_or_disjoint S i with hsub | hdis
  · have hi : SupportedOn (L.gate i) (L.lightCone S) := (L.locality i).mono hsub
    exact (hi.mul_same hP).mul_same hi.conjTranspose
  · rw [hP.conjugate_disjoint (L.locality i) hdis.symm (L.unitary i)]
    exact hP

/-- The unique gate block containing a site, or that idle site's singleton. -/
def Layer.blockAt {q : ℕ} (L : Layer n dim q) (x : Fin n) : Finset (Fin n) := by
  classical
  exact if h : ∃ i, x ∈ L.support i then L.support (Classical.choose h) else {x}

theorem Layer.mem_blockAt {q : ℕ} (L : Layer n dim q) (x : Fin n) :
    x ∈ L.blockAt x := by
  classical
  unfold Layer.blockAt
  split_ifs with h
  · exact Classical.choose_spec h
  · simp

theorem Layer.blockAt_card_le {q : ℕ} (L : Layer n dim q) (x : Fin n) (hq : 1 ≤ q) :
    (L.blockAt x).card ≤ q := by
  classical
  unfold Layer.blockAt
  split_ifs with h
  · exact L.arity (Classical.choose h)
  · simpa using hq

theorem Layer.blockAt_eq_of_mem {q : ℕ} (L : Layer n dim q) (i : Fin n)
    (x : Fin n) (hx : x ∈ L.support i) : L.blockAt x = L.support i := by
  classical
  unfold Layer.blockAt
  split_ifs with h
  · have hci : Classical.choose h = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (L.disjoint _ _ hne) (Classical.choose_spec h) hx
    rw [hci]
  · exact False.elim (h ⟨i, hx⟩)

theorem Layer.lightCone_subset_blocks {q : ℕ} (L : Layer n dim q)
    (S : Finset (Fin n)) : L.lightCone S ⊆ S.biUnion L.blockAt := by
  classical
  intro y hy
  rcases Finset.mem_union.mp hy with hyS | hyA
  · exact Finset.mem_biUnion.mpr ⟨y, hyS, L.mem_blockAt y⟩
  · obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hyA
    have hact : ¬ Disjoint (L.support i) S := (Finset.mem_filter.mp hi).2
    have hex : ∃ x, x ∈ L.support i ∧ x ∈ S := by
      by_contra hn
      apply hact
      apply Finset.disjoint_left.mpr
      intro x hxi hxS
      exact hn ⟨x, hxi, hxS⟩
    obtain ⟨x, hxi, hxS⟩ := hex
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hxS, ?_⟩
    rw [L.blockAt_eq_of_mem i x hxi]
    exact hyi

/-- Disjoint q-ary gates increase the number of supported sites by at most q. -/
theorem Layer.lightCone_card_le {q : ℕ} (L : Layer n dim q)
    (S : Finset (Fin n)) (hq : 1 ≤ q) : (L.lightCone S).card ≤ q * S.card := by
  classical
  calc
    (L.lightCone S).card ≤ (S.biUnion L.blockAt).card :=
      Finset.card_le_card (L.lightCone_subset_blocks S)
    _ ≤ ∑ x ∈ S, (L.blockAt x).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, q := Finset.sum_le_sum fun x _ => L.blockAt_card_le x hq
    _ = q * S.card := by simp [Nat.mul_comm]

/-- Evaluation in physical execution order: the first listed layer acts first. -/
def layerSequenceEval {q : ℕ} : List (Layer n dim q) → Operator (PhysicalBasis n dim)
  | [] => 1
  | L :: layers => layerSequenceEval layers * L.eval

def layerSequenceCone {q : ℕ} : List (Layer n dim q) → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | L :: layers, S => layerSequenceCone layers (L.lightCone S)

theorem layerSequenceEval_eq_reverse_prod {q : ℕ} (layers : List (Layer n dim q)) :
    layerSequenceEval layers = (layers.map Layer.eval).reverse.prod := by
  induction layers with
  | nil => simp [layerSequenceEval]
  | cons L layers ih =>
      simp [layerSequenceEval, ih, List.reverse_cons, List.prod_append]

theorem layerSequence_conjugate_supportedOn {q : ℕ} (layers : List (Layer n dim q))
    (S : Finset (Fin n)) {O : Operator (PhysicalBasis n dim)} (hO : SupportedOn O S) :
    SupportedOn (layerSequenceEval layers * O * (layerSequenceEval layers).conjTranspose)
      (layerSequenceCone layers S) := by
  induction layers generalizing S O with
  | nil => simpa [layerSequenceEval, layerSequenceCone] using hO
  | cons L layers ih =>
      have hinner := L.conjugate_supportedOn S hO
      have houter := ih (L.lightCone S) hinner
      simpa only [layerSequenceEval, layerSequenceCone, Matrix.conjTranspose_mul,
        mul_assoc] using houter

theorem layerSequenceCone_card_le {q : ℕ} (layers : List (Layer n dim q))
    (S : Finset (Fin n)) (hq : 1 ≤ q) :
    (layerSequenceCone layers S).card ≤ q ^ layers.length * S.card := by
  induction layers generalizing S with
  | nil => simp [layerSequenceCone]
  | cons L layers ih =>
      calc
        (layerSequenceCone (L :: layers) S).card =
            (layerSequenceCone layers (L.lightCone S)).card := rfl
        _ ≤ q ^ layers.length * (L.lightCone S).card := ih (L.lightCone S)
        _ ≤ q ^ layers.length * (q * S.card) :=
          Nat.mul_le_mul_left _ (L.lightCone_card_le S hq)
        _ = q ^ (L :: layers).length * S.card := by
          simp only [List.length_cons, pow_succ]
          ring

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_Support
