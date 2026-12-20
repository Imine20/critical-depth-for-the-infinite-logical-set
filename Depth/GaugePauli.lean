module

public import Depth.GaugeTrace
public import Depth.DepthBaseSynthesis

/-!
# The centralizer of a Pauli gauge group

The code is the entire fixed space of a stabilizer subgroup. Gauge
operators preserve the encoding and their restrictions span the full
matrix algebra of the gauge factor. Neither the distance nor a logical
action for a centralizing Pauli is part of this structural hypothesis.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix
open scoped Kronecker
set_option maxHeartbeats 1500000

variable {n K g d : ℕ}

abbrev PauliGroupOn (n : ℕ) := Subgroup (Matrix.unitaryGroup (QubitBasis n) ℂ)

def GaugeSystem (V : Matrix (QubitBasis n) (Fin K × Fin g) ℂ) (G : PauliGroupOn n) : Prop :=
  (∃ S : PauliGroupOn n, S ≤ G ∧ Set.range (fun v => V.mulVec v) =
    {v | ∀ U ∈ S, U.val.mulVec v = v}) ∧
  (∀ U ∈ G, IsPauli U.val ∧ ∃ Z : Matrix.unitaryGroup (Fin g) ℂ,
    U.val * V = V * ((1 : Operator (Fin K)) ⊗ₖ Z.val)) ∧
  Submodule.span ℂ {Z : Operator (Fin g) | ∃ U ∈ G,
    U.val * V = V * ((1 : Operator (Fin K)) ⊗ₖ Z)} = ⊤

def BareLogical (V : Matrix (QubitBasis n) (Fin K × Fin g) ℂ) (G : PauliGroupOn n)
    (p : Fin n → SinglePauli) : Prop :=
  (∀ U ∈ G, U.val * pauliMatrix 0 p = pauliMatrix 0 p * U.val) ∧
  ¬ ∃ c : ℂ, pauliMatrix 0 p * V = c • V

def BareMinimum (V : Matrix (QubitBasis n) (Fin K × Fin g) ℂ) (G : PauliGroupOn n)
    (d : ℕ) : Prop :=
  (∀ p, BareLogical V G p → d ≤ (pauliSupport p).card) ∧
  ∃ p, BareLogical V G p ∧ (pauliSupport p).card = d

variable (C : Code n (fun _ => 2) K g) {G : PauliGroupOn n}

theorem gauge_anticommute_trace_zero (P : Operator (QubitBasis n))
    (U : Matrix.unitaryGroup (QubitBasis n) ℂ) (Z : Matrix.unitaryGroup (Fin g) ℂ)
    (hu : U.val * C.encoding = C.encoding * ((1 : Operator (Fin K)) ⊗ₖ Z.val))
    (hp : U.val * P = -(P * U.val)) :
    gaugeTr (C.encoding.conjTranspose * P * C.encoding) = 0 := by
  let T := (1 : Operator (Fin K)) ⊗ₖ Z.val
  let E := C.encoding.conjTranspose
  let A := E * P * C.encoding
  have hT : IsUnitary T := point_kronecker_isUnitary _ _ isUnitary_one ⟨Z.2.1, Z.2.2⟩
  have ha : E * star U.val = star T * E := by
    change C.encoding.conjTranspose * U.val.conjTranspose =
      T.conjTranspose * C.encoding.conjTranspose
    unfold T
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hu
  have hdual : E * U.val = T * E := by
    calc
      E * U.val = (T * star T) * E * U.val := by rw [hT.2, Matrix.one_mul]
      _ = T * (star T * E) * U.val := by simp only [Matrix.mul_assoc]
      _ = T * E := by
        rw [← ha, Matrix.mul_assoc, Matrix.mul_assoc, U.2.1, Matrix.mul_one]
  have hanti : T * A = -(A * T) := by
    calc
      T * A = E * (U.val * P) * C.encoding := by
        simp only [A, ← Matrix.mul_assoc, ← hdual]
      _ = -(A * T) := by
        rw [hp]
        simp only [A, T, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hu]
  have e : gaugeTr A = -gaugeTr A := by
    calc
      gaugeTr A = gaugeTr (T * A * star T) := by
        have ez : star T = (1 : Operator (Fin K)) ⊗ₖ star Z.val := by
          change T.conjTranspose = _
          rw [show T = _ from rfl, conjTranspose_kronecker_operators, Matrix.conjTranspose_one]
          rfl
        rw [ez]
        unfold T
        rw [gaugeTr_covariant _ _ _ _ _ Z.2.1, Matrix.one_mul, Matrix.mul_one]
      _ = -gaugeTr A := by
        rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, hT.2, Matrix.mul_one]
        ext
        simp [gaugeTr]
  change gaugeTr A = 0
  ext i j
  have he := congrFun (congrFun e i) j
  change gaugeTr A i j = -(gaugeTr A i j) at he
  change gaugeTr A i j = 0
  linear_combination (1 / 2 : ℂ) * he

theorem short_pauli_trace (hG : GaugeSystem C.encoding G)
    (hmin : ∀ p, BareLogical C.encoding G p → d ≤ (pauliSupport p).card)
    (p : Fin n → SinglePauli) (hp : (pauliSupport p).card < d) :
    IsScalar (gaugeTr (C.encoding.conjTranspose * pauliMatrix 0 p * C.encoding)) := by
  classical
  by_cases h : ∀ U ∈ G, U.val * pauliMatrix 0 p = pauliMatrix 0 p * U.val
  · have hs : ∃ c : ℂ, pauliMatrix 0 p * C.encoding = c • C.encoding := by
      by_contra hn
      exact (not_le.mpr hp) (hmin p ⟨h, hn⟩)
    obtain ⟨c, hc⟩ := hs
    rw [Matrix.mul_assoc, hc, Matrix.mul_smul, C.isometry, gaugeTr_smul,
      ← Matrix.one_kronecker_one (α := ℂ) (m := Fin K) (n := Fin g), gaugeTr_tensor,
      smul_smul]
    exact ⟨_, rfl⟩
  · push Not at h
    obtain ⟨U, hu, hne⟩ := h
    obtain ⟨⟨a, q, eq⟩, Z, he⟩ := hG.2.1 U hu
    have e := pauliMatrix_commute_or_anticommute a 0 q p
    rw [← eq] at e
    rw [gauge_anticommute_trace_zero C _ U Z he (e.resolve_left hne)]
    exact ⟨0, (zero_smul ℂ _).symm⟩

/-- A short supported operator is a linear combination of short Paulis. -/
theorem traceDetects_of_bare (hG : GaugeSystem C.encoding G)
    (hmin : ∀ p, BareLogical C.encoding G p → d ≤ (pauliSupport p).card) :
    TraceDetectsBelow C d := by
  intro S hS O hO
  obtain ⟨A, rfl⟩ := hO
  have hA : A ∈ pauliTensorSpan S := by rw [tensorPauli_span_eq_top]; trivial
  change IsScalar (gaugeTr (C.encoding.conjTranspose * (localEmbedLinearMap S A) * C.encoding))
  induction hA using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨p, rfl⟩ := hx
    change IsScalar (gaugeTr (C.encoding.conjTranspose * localEmbed S (tensorPauli p) * C.encoding))
    rw [← pauliMatrix_extendLocalPauli_eq_localEmbed S p]
    exact short_pauli_trace C hG hmin _ (lt_of_le_of_lt (Finset.card_le_card
      (pauliSupport_subset_of_outside_identity S _ (by
        intro i hi
        simp [extendLocalPauli, hi]))) hS)
  | zero =>
    refine ⟨0, ?_⟩
    ext
    simp [gaugeTr]
  | add A B _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨a+b, ?_⟩
    rw [map_add, Matrix.mul_add, Matrix.add_mul, gaugeTr_add, ha, hb, add_smul]
  | smul c A _ ha =>
    obtain ⟨a,ha⟩ := ha
    refine ⟨c*a, ?_⟩
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, gaugeTr_smul, ha, smul_smul]

end CriticalDepth.Manuscript
