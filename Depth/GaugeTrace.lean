module

public import Depth.DepthBaseCircuits

/-!
# Compression followed by the unnormalised gauge trace

The trace test loses the factor g, which is invertible in every extension
field of ℂ used below. It is weaker than requiring gauge-only compression.
-/

@[expose] public section

noncomputable section
namespace CriticalDepth.Manuscript
open Matrix
open scoped Kronecker

variable {K g n : ℕ} {F : Type*} [Field F]
local notation "Mat" k => Matrix (Fin k) (Fin k) F
local notation "Joint" => Matrix (Fin K × Fin g) (Fin K × Fin g) F

def gaugeTr (A : Joint) : Mat K := fun i j => ∑ a, A (i, a) (j, a)

theorem gaugeTr_add (A B : Joint) : gaugeTr (A+B) = gaugeTr A + gaugeTr B := by
  ext
  simp [gaugeTr, Finset.sum_add_distrib]

theorem gaugeTr_smul (u : F) (A : Joint) : gaugeTr (u • A) = u • gaugeTr A := by
  ext
  simp [gaugeTr, Finset.mul_sum]

theorem gaugeTr_tensor (A : Mat K) (B : Mat g) :
    gaugeTr (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp [gaugeTr, trace, ← Finset.mul_sum, mul_comm]

theorem gaugeTr_left (W : Mat K) (A : Joint) :
    gaugeTr ((W ⊗ₖ (1 : Mat g)) * A) = W * gaugeTr A := by
  ext i j
  simp [gaugeTr, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
    ite_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem gaugeTr_right (A : Joint) (W : Mat K) :
    gaugeTr (A * (W ⊗ₖ (1 : Mat g))) = gaugeTr A * W := by
  ext i j
  simp [gaugeTr, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem gaugeTr_cycle (Z : Mat g) (A : Joint) :
    gaugeTr (((1 : Mat K) ⊗ₖ Z) * A) = gaugeTr (A * ((1 : Mat K) ⊗ₖ Z)) := by
  ext i j
  simp [gaugeTr, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
    mul_ite]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem gaugeTr_covariant (W Wi : Mat K) (Z Zi : Mat g) (A : Joint)
    (hZ : Zi * Z = 1) :
    gaugeTr ((W ⊗ₖ Z) * A * (Wi ⊗ₖ Zi)) = W * gaugeTr A * Wi := by
  have hleft : W ⊗ₖ Z = (W ⊗ₖ (1 : Mat g)) * ((1 : Mat K) ⊗ₖ Z) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hright : Wi ⊗ₖ Zi = ((1 : Mat K) ⊗ₖ Zi) * (Wi ⊗ₖ (1 : Mat g)) := by
    rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [hleft, hright, ← Matrix.mul_assoc _ _ (Wi ⊗ₖ (1 : Mat g)), gaugeTr_right,
    Matrix.mul_assoc (W ⊗ₖ (1 : Mat g)), Matrix.mul_assoc (W ⊗ₖ (1 : Mat g)),
    gaugeTr_left, Matrix.mul_assoc ((1 : Mat K) ⊗ₖ Z) A, gaugeTr_cycle, Matrix.mul_assoc A,
    ← Matrix.mul_kronecker_mul, hZ, one_mul, Matrix.one_kronecker_one, mul_one]

variable {dim : Fin n → ℕ} [Algebra ℂ F]

/-- The distance test used in the two-cone argument. -/
def TraceDetectsBelow (C : Code n dim K g) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → ∀ O : Operator (PhysicalBasis n dim),
    SupportedOn O S → IsScalar (gaugeTr (C.encoding.conjTranspose * O * C.encoding))

def traceSpace (C : Code n dim K g) :
    Submodule F (Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) F) where
  carrier := {O | ∃ z : F, gaugeTr (C.encoding.conjTranspose.map (algebraMap ℂ F) * O *
    C.encoding.map (algebraMap ℂ F)) = z • (1 : Mat K)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    ext
    simp [gaugeTr]
  add_mem' := by
    rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, gaugeTr_add, ha, hb, add_smul]
  smul_mem' := by
    rintro z A ⟨a,ha⟩
    refine ⟨z*a, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, gaugeTr_smul, ha, smul_smul]

theorem traceSpace_of_support (C : Code n dim K g) {d : ℕ}
    (h : TraceDetectsBelow C d) (S : Finset (Fin n)) (hc : S.card < d) :
    supportedSpan (K := F) S ≤ traceSpace (F := F) C := by
  apply Submodule.span_le.mpr
  rintro _ ⟨O, hO, rfl⟩
  obtain ⟨z, hz⟩ := h S hc O hO
  refine ⟨algebraMap ℂ F z, ?_⟩
  change gaugeTr (C.encoding.conjTranspose.map (algebraMap ℂ F) * O.map (algebraMap ℂ F) *
    C.encoding.map (algebraMap ℂ F)) = _
  rw [← constantMatrix_mul, ← constantMatrix_mul]
  ext i j
  have e := congrArg (algebraMap ℂ F) (congrFun (congrFun hz i) j)
  simpa [gaugeTr, Matrix.one_apply, apply_ite] using e

omit [Algebra ℂ F] in
theorem trace_generator_scalar [CharZero F] (hg : 1 ≤ g) (A : Mat K) (B : Mat g) (z : F)
    (h : gaugeTr (A ⊗ₖ (1 : Mat g) + (1 : Mat K) ⊗ₖ B) = z • (1 : Mat K)) :
    ∃ u : F, A = u • (1 : Mat K) := by
  rw [gaugeTr_add, gaugeTr_tensor, gaugeTr_tensor, trace_one, Fintype.card_fin] at h
  have e : (g : F) • A = (z - B.trace) • (1 : Mat K) := by
    rw [sub_smul, eq_sub_iff_add_eq]
    exact h
  have hn : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨(g : F)⁻¹ * (z - B.trace), by rw [← smul_smul, ← e, inv_smul_smul₀ hn]⟩

end CriticalDepth.Manuscript
