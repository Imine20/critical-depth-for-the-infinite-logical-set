module

public import Depth.DepthBaseSynthesis

@[expose] public section

set_option maxHeartbeats 3000000

/- MainExamples -/
section Merged_MainExamples
/-!
# Closed calls of the manuscript results for the explicit four-qubit code

Every code, stabilizer, and distance premise is supplied by the concrete
example. The only parameter below is the arbitrary finite unary depth budget.
These declarations are candidates until their recorded build and recursive
axiom audit succeed.
-/

namespace CriticalDepth.Manuscript.MainExamples

theorem fourQubit_binary_criticalDepth : Arithmetic.criticalDepth 2 2 = 1 := by
  have hm : Nat.clog 2 2 = 1 :=
    Arithmetic.clog_eq_one_of_distance_le_arity 2 2 (by decide) (by decide) (by decide)
  norm_num [Arithmetic.criticalDepth, hm]

/-- A direct call of the original at-most-depth finiteness and non-density result. -/
theorem fourQubit_binary_depthZero_finite_nondense :
    (arbitraryLogicalImageAtMost FourQubit.code 2 0).Finite ∧
      ¬ Dense (projectiveUnitaryToOperator (Fin 4) ⁻¹'
        arbitraryLogicalImageAtMost FourQubit.code 2 0) := by
  apply theoremOneAtMost_proved 4 4 1 2 (fun _ => 2)
    (by decide) (by decide) (by decide) (by decide)
    FourQubit.code FourQubit.detectsBelow_two 2 0
  left
  constructor
  · decide
  · rw [fourQubit_binary_criticalDepth]
    decide

/-- Unary gates have a finite logical image at every finite total-depth budget. -/
theorem fourQubit_unary_budget_finite_nondense (h : ℕ) :
    (arbitraryLogicalImageAtMost FourQubit.code 1 h).Finite ∧
      ¬ Dense (projectiveUnitaryToOperator (Fin 4) ⁻¹'
        arbitraryLogicalImageAtMost FourQubit.code 1 h) := by
  exact theoremOneAtMost_proved 4 4 1 2 (fun _ => 2)
    (by decide) (by decide) (by decide) (by decide)
    FourQubit.code FourQubit.detectsBelow_two 1 h (Or.inr rfl)

/-- A direct call of Theorem 2 with its original common total-depth budget. -/
theorem fourQubit_binary_critical_subgroup :
    hInfinityAtMost FourQubit.code 2 = 1 ∧
      HasContinuousLogicalSubgroupAtMost FourQubit.code 2 1 := by
  have hh := theoremTwoAtMost_proved 4 2 2 2
    (by decide) (by decide) (by decide)
    FourQubit.code FourQubit.isStabilizer FourQubit.hasActualDistance_two
  simpa [fourQubit_binary_criticalDepth] using hh

/-- The corresponding exact-depth statement also calls the closed original target. -/
theorem fourQubit_binary_exactDepth_critical_subgroup :
    hInfinity FourQubit.code 2 = 1 ∧
      HasContinuousLogicalSubgroup FourQubit.code 2 1 := by
  have hh := theoremTwo_proved 4 2 2 2
    (by decide) (by decide) (by decide)
    FourQubit.code FourQubit.isStabilizer FourQubit.hasActualDistance_two
  simpa [fourQubit_binary_criticalDepth] using hh

/-- The actual infinite image at budget one, obtained from the constructed family. -/
theorem fourQubit_binary_budgetOne_infinite :
    (arbitraryLogicalImageAtMost FourQubit.code 2 1).Infinite := by
  have hh := (stabilizer_critical_logical_image (k := 2) (d := 2) (q := 2) FourQubit.code
    (by decide) (by decide) (by decide)
    FourQubit.isStabilizer FourQubit.hasActualDistance_two).1
  rw [fourQubit_binary_criticalDepth] at hh
  exact hh.mono (logicalImage_subset_atMost FourQubit.code 2 1 1 (le_refl _))

end CriticalDepth.Manuscript.MainExamples
end Merged_MainExamples

/- PositiveDepth -/
section Merged_PositiveDepth
/-!
# Positive-depth critical onset for the current manuscript

The current manuscript minimizes over positive depth budgets. The stronger
nonnegative-budget results remain available in MainResults. Finiteness at
budget zero makes the two critical-depth definitions equal, including when
neither definition has a finite value.
-/

noncomputable section

namespace CriticalDepth.Manuscript

variable {n ℓ g d k q : ℕ} {dim : Fin n → ℕ}

/-- The current manuscript's minimum over integer depth budgets h ≥ 1. -/
def hInfinityPositiveAtMost (C : Code n dim ℓ g) (q : ℕ) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, 1 ≤ h ∧ r = (h : ℕ∞) ∧
    (arbitraryLogicalImageAtMost C q h).Infinite}

/-- Excluding budget zero changes nothing when its logical image is finite. -/
theorem hInfinityPositiveAtMost_eq_hInfinityAtMost (C : Code n dim ℓ g) (q : ℕ)
    (hzero : (arbitraryLogicalImageAtMost C q 0).Finite) :
    hInfinityPositiveAtMost C q = hInfinityAtMost C q := by
  unfold hInfinityPositiveAtMost hInfinityAtMost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨h, _hpositive, hr, hinfinite⟩
    exact ⟨h, hr, hinfinite⟩
  · rintro ⟨h, hr, hinfinite⟩
    have hpositive : 1 ≤ h := by
      by_contra hn
      have hz : h = 0 := by omega
      subst h
      exact hinfinite hzero
    exact ⟨h, hpositive, hr, hinfinite⟩

/-- The current Theorem 1 restricts attention to h ≥ 1 and q ≥ 2. -/
def theoremOnePositive : Prop :=
  ∀ (n ℓ g d : ℕ) (dim : Fin n → ℕ), 1 ≤ n → 2 ≤ ℓ → 1 ≤ g → 2 ≤ d →
    ∀ C : Code n dim ℓ g, DetectsBelow C d → ∀ q h : ℕ,
      2 ≤ q → 1 ≤ h → h < Arithmetic.criticalDepth q d →
      (arbitraryLogicalImageAtMost C q h).Finite ∧
        ¬ Dense (projectiveUnitaryToOperator (Fin ℓ) ⁻¹'
          arbitraryLogicalImageAtMost C q h)

/-- A direct restriction of the stronger closed common-budget theorem. -/
theorem theoremOnePositive_proved : theoremOnePositive := by
  intro n ℓ g d dim hn hℓ hg hd C hdetect q h hq _hpositive hbelow
  exact theoremOneAtMost_proved n ℓ g d dim hn hℓ hg hd C hdetect q h
    (Or.inl ⟨hq, hbelow⟩)

private theorem positiveDepth_sites_positive (C : Code n dim ℓ g) (hd : 2 ≤ d)
    (hdistance : HasActualDistance C d) : 1 ≤ n := by
  obtain ⟨S, hS, _O, _hO, _hnongauge⟩ := hdistance.2
  have hsites : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega

private theorem positiveDepth_two_le_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ k =>
      have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) k
      rw [pow_succ]
      omega

private theorem positiveDepth_criticalDepth_positive (q d : ℕ)
    (hq : 2 ≤ q) (hd : 2 ≤ d) : 0 < Arithmetic.criticalDepth q d := by
  have hm : 0 < Nat.clog q d := Arithmetic.clog_pos_of_two_le q d hq hd
  unfold Arithmetic.criticalDepth
  omega

/-- Current Theorem 2 with its positive-depth definition of h∞. -/
def theoremTwoPositive : Prop :=
  ∀ (n k d q : ℕ), 1 ≤ k → 2 ≤ d → 2 ≤ q →
    ∀ C : Code n (fun _ => 2) (2 ^ k) 1,
      IsStabilizer C → HasActualDistance C d →
        hInfinityPositiveAtMost C q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
          HasContinuousLogicalSubgroupAtMost C q (Arithmetic.criticalDepth q d)

/-- The updated critical-depth conclusion follows from the closed main results. -/
theorem theoremTwoPositive_proved : theoremTwoPositive := by
  intro n k d q hk hd hq C hstabilizer hdistance
  have hzero : (arbitraryLogicalImageAtMost C q 0).Finite :=
    (theoremOneAtMost_proved n (2 ^ k) 1 d (fun _ => 2)
      (positiveDepth_sites_positive C hd hdistance) (positiveDepth_two_le_two_pow k hk)
      (by decide) hd C hdistance.1 q 0
      (Or.inl ⟨hq, positiveDepth_criticalDepth_positive q d hq hd⟩)).1
  obtain ⟨hcritical, hcontinuous⟩ :=
    theoremTwoAtMost_proved n k d q hk hd hq C hstabilizer hdistance
  exact ⟨(hInfinityPositiveAtMost_eq_hInfinityAtMost C q hzero).trans hcritical,
    hcontinuous⟩

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_PositiveDepth

/- IntegratedStatements -/
section Merged_IntegratedStatements
/-!
# Three-layer statement integration

Layer 1: the manuscript's finite-dimensional complex-coordinate objects.
Layer 2: explicit readable definitions and statements in this namespace.
Layer 3: proved bridges to the accepted project definitions and closing proofs.

This review wrapper imports the existing project development. Its body can also
be appended after those mathematical modules in a flattened single source file.
The wrapper alone does not flatten their auxiliary proofs or provide a generic
transport API from arbitrary Hilbert-space carriers. One global phase is used.
-/

noncomputable section

namespace CriticalDepth.ReviewIntegration

open Matrix
open scoped Kronecker

variable {n K g q h k : ℕ} {dim : Fin n → ℕ}

abbrev RegisterBasis (n : ℕ) (dim : Fin n → ℕ) := Manuscript.PhysicalBasis n dim
abbrev LocalBasis (dim : Fin n → ℕ) (S : Finset (Fin n)) := Manuscript.LocalBasis dim S
abbrev Code (n : ℕ) (dim : Fin n → ℕ) (K g : ℕ) := Manuscript.Code n dim K g

/-- The aliased Code contains an encoding matrix with exactly this isometry field. -/
theorem code_isometry (C : Code n dim K g) :
    C.encoding.conjTranspose * C.encoding = 1 := C.isometry

def localEmbed (S : Finset (Fin n)) (A : Operator (LocalBasis dim S)) :
    Operator (RegisterBasis n dim) := by
  classical
  exact fun x y => if ∀ i, i ∉ S → x i = y i then
    A (fun i => x i.1) (fun i => y i.1) else 0

theorem localEmbed_eq (S : Finset (Fin n)) (A : Operator (LocalBasis dim S)) :
    localEmbed S A = Manuscript.localEmbed S A := rfl

def SupportedOn (O : Operator (RegisterBasis n dim)) (S : Finset (Fin n)) : Prop :=
  ∃ A : Operator (LocalBasis dim S), O = localEmbed S A

theorem supportedOn_iff (O : Operator (RegisterBasis n dim)) (S : Finset (Fin n)) :
    SupportedOn O S ↔ Manuscript.SupportedOn O S := Iff.rfl

def GaugeOnly (C : Code n dim K g) (O : Operator (RegisterBasis n dim)) : Prop :=
  ∃ M : Operator (Fin g),
    C.encoding.conjTranspose * O * C.encoding = (1 : Operator (Fin K)) ⊗ₖ M

theorem gaugeOnly_iff (C : Code n dim K g) (O : Operator (RegisterBasis n dim)) :
    GaugeOnly C O ↔ Manuscript.GaugeOnly C O := Iff.rfl

/-- All supported operators are quantified over, without a Pauli or unitarity restriction. -/
def DetectsBelow (C : Code n dim K g) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d →
    ∀ O : Operator (RegisterBasis n dim), SupportedOn O S → GaugeOnly C O

theorem detectsBelow_iff (C : Code n dim K g) (d : ℕ) :
    DetectsBelow C d ↔ Manuscript.DetectsBelow C d := Iff.rfl

def HasActualDistance (C : Code n dim K g) (d : ℕ) : Prop :=
  DetectsBelow C d ∧ ∃ S : Finset (Fin n), S.card = d ∧
    ∃ O : Operator (RegisterBasis n dim), SupportedOn O S ∧ ¬ GaugeOnly C O

theorem hasActualDistance_iff (C : Code n dim K g) (d : ℕ) :
    HasActualDistance C d ↔ Manuscript.HasActualDistance C d := Iff.rfl

def Implements (C : Code n dim K g) (U : Operator (RegisterBasis n dim))
    (W : Operator (Fin K)) : Prop :=
  IsUnitary W ∧ ∃ Z : Operator (Fin g), IsUnitary Z ∧
    U * C.encoding = C.encoding * (W ⊗ₖ Z)

theorem implements_iff (C : Code n dim K g) (U : Operator (RegisterBasis n dim))
    (W : Operator (Fin K)) : Implements C U W ↔ Manuscript.Implements C U W := Iff.rfl

/-- A gate has support, matrix, arity, locality and unitarity fields. A layer
has an arbitrary finite gate list and its pairwise-disjointness field. -/
abbrev Gate (n : ℕ) (dim : Fin n → ℕ) (q : ℕ) := Manuscript.ListGate n dim q
abbrev Layer (n : ℕ) (dim : Fin n → ℕ) (q : ℕ) := Manuscript.ArbitraryLayer n dim q
abbrev Circuit (n : ℕ) (dim : Fin n → ℕ) (q r : ℕ) := Fin r → Layer n dim q

theorem gate_conditions (G : Gate n dim q) :
    G.support.card ≤ q ∧ SupportedOn G.gate G.support ∧ IsUnitary G.gate :=
  ⟨G.arity, G.locality, G.unitary⟩

theorem layer_disjoint (L : Layer n dim q) :
    L.gates.Pairwise (fun G H => Disjoint G.support H.support) := L.disjoint

def layerEval (L : Layer n dim q) : Operator (RegisterBasis n dim) :=
  (L.gates.map Manuscript.ListGate.gate).reverse.prod

def circuitEval {r : ℕ} (c : Circuit n dim q r) : Operator (RegisterBasis n dim) :=
  (List.ofFn fun i => layerEval (c i)).reverse.prod

theorem circuitEval_eq {r : ℕ} (c : Circuit n dim q r) :
    circuitEval c = Manuscript.arbitraryCircuitEval c := rfl

def logicalImageExact (C : Code n dim K g) (q r : ℕ) : Set (ProjectiveOperator (Fin K)) :=
  {a | ∃ c : Circuit n dim q r, ∃ W : Operator (Fin K),
    Implements C (circuitEval c) W ∧ projectiveClass W = a}

theorem logicalImageExact_eq (C : Code n dim K g) (q r : ℕ) :
    logicalImageExact C q r = Manuscript.arbitraryLogicalImage C q r := rfl

/-- One common budget, including exact depth zero. No generated-group closure is taken. -/
def logicalImageAtMost (C : Code n dim K g) (q h : ℕ) : Set (ProjectiveOperator (Fin K)) :=
  {a | ∃ r : ℕ, r ≤ h ∧ a ∈ logicalImageExact C q r}

theorem logicalImageAtMost_eq (C : Code n dim K g) (q h : ℕ) :
    logicalImageAtMost C q h = Manuscript.arbitraryLogicalImageAtMost C q h := rfl

/-- Actual PU(K), with its quotient topology, rather than an ambient matrix quotient. -/
abbrev PU (K : ℕ) := ProjectiveUnitary (Fin K)

def logicalImagePU (C : Code n dim K g) (q h : ℕ) : Set (PU K) :=
  projectiveUnitaryToOperator (Fin K) ⁻¹' logicalImageAtMost C q h

theorem logicalImageAtMost_subset_unitaryRange (C : Code n dim K g) (q h : ℕ) :
    logicalImageAtMost C q h ⊆ Set.range (projectiveUnitaryToOperator (Fin K)) := by
  rintro a ⟨r, _hr, c, W, hW, hclass⟩
  exact ⟨unitaryProjectiveClass ⟨W, hW.1⟩, hclass⟩

theorem logicalImagePU_image_eq (C : Code n dim K g) (q h : ℕ) :
    projectiveUnitaryToOperator (Fin K) '' logicalImagePU C q h =
      logicalImageAtMost C q h := by
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro ha
    obtain ⟨u, hu⟩ := logicalImageAtMost_subset_unitaryRange C q h ha
    refine ⟨u, ?_, hu⟩
    change projectiveUnitaryToOperator (Fin K) u ∈ logicalImageAtMost C q h
    rw [hu]
    exact ha

theorem logicalImage_finite_iff (C : Code n dim K g) (q h : ℕ) :
    (logicalImagePU C q h).Finite ↔ (logicalImageAtMost C q h).Finite := by
  constructor
  · intro hf
    rw [← logicalImagePU_image_eq C q h]
    exact hf.image (projectiveUnitaryToOperator (Fin K))
  · intro hf
    exact finite_projectiveUnitary_preimage (logicalImageAtMost C q h) hf

theorem logicalImage_infinite_iff (C : Code n dim K g) (q h : ℕ) :
    (logicalImagePU C q h).Infinite ↔ (logicalImageAtMost C q h).Infinite :=
  not_congr (logicalImage_finite_iff C q h)

def hInfinityPositive (C : Code n dim K g) (q : ℕ) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, 1 ≤ h ∧ r = (h : ℕ∞) ∧ (logicalImagePU C q h).Infinite}

theorem hInfinityPositive_eq_original (C : Code n dim K g) (q : ℕ) :
    hInfinityPositive C q = Manuscript.hInfinityPositiveAtMost C q := by
  unfold hInfinityPositive Manuscript.hInfinityPositiveAtMost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨h, hp, hr, hi⟩
    exact ⟨h, hp, hr, (logicalImage_infinite_iff C q h).1 hi⟩
  · rintro ⟨h, hp, hr, hi⟩
    exact ⟨h, hp, hr, (logicalImage_infinite_iff C q h).2 hi⟩

def IsPauli (U : Operator (RegisterBasis n (fun _ => 2))) : Prop :=
  ∃ phase : Fin 4, ∃ p : Fin n → Manuscript.SinglePauli, U = Manuscript.pauliMatrix phase p

/-- The encoding range is the entire common +1 fixed space of the Pauli subgroup. -/
def IsStabilizer (C : Code n (fun _ => 2) (2 ^ k) 1) : Prop :=
  ∃ S : Subgroup (Matrix.unitaryGroup (RegisterBasis n (fun _ => 2)) ℂ),
    (∀ U ∈ S, IsPauli (U : Operator (RegisterBasis n (fun _ => 2)))) ∧
    Set.range (fun v => C.encoding.mulVec v) =
      {v | ∀ U ∈ S, (U : Operator (RegisterBasis n (fun _ => 2))).mulVec v = v}

theorem isStabilizer_iff (C : Code n (fun _ => 2) (2 ^ k) 1) :
    IsStabilizer C ↔ Manuscript.IsStabilizer C := Iff.rfl

/-- Continuous real-parameter unitary homomorphism, nontrivial modulo one phase,
with every value in the common-budget PU image. No U(1)-isomorphism is asserted. -/
def ContinuousLogicalSubgroup (C : Code n (fun _ => 2) K 1) (q h : ℕ) : Prop :=
  ∃ W : ℝ → Operator (Fin K), ∃ hW : ∀ t, IsUnitary (W t),
    Continuous W ∧ W 0 = 1 ∧ (∀ s t, W (s + t) = W s * W t) ∧
    (∃ t, ¬ ProjectivelyEquivalent (W t) 1) ∧
    (∀ t, unitaryProjectiveClass ⟨W t, hW t⟩ ∈ logicalImagePU C q h)

theorem continuousLogicalSubgroup_iff (C : Code n (fun _ => 2) K 1) (q h : ℕ) :
    ContinuousLogicalSubgroup C q h ↔ Manuscript.HasContinuousLogicalSubgroupAtMost C q h := by
  constructor
  · rintro ⟨W, hW, hc, hz, ha, hn, hm⟩
    exact ⟨W, hc, hW, hz, ha, hn, hm⟩
  · rintro ⟨W, hc, hW, hz, ha, hn, hm⟩
    exact ⟨W, hW, hc, hz, ha, hn, hm⟩

/-- Current manuscript Theorem 1, entirely in actual PU(K). -/
def TheoremOne : Prop :=
  ∀ (n K g d : ℕ) (dim : Fin n → ℕ), 1 ≤ n → 2 ≤ K → 1 ≤ g → 2 ≤ d →
    ∀ C : Code n dim K g, DetectsBelow C d → ∀ q h : ℕ,
      2 ≤ q → 1 ≤ h → h < Arithmetic.criticalDepth q d →
      (logicalImagePU C q h).Finite ∧ ¬ Dense (logicalImagePU C q h)

theorem theoremOne_iff_original : TheoremOne ↔ Manuscript.theoremOnePositive := by
  constructor
  · intro ht n K g d dim hn hK hg hd C hdetect q h hq hp hb
    obtain ⟨hf, hnd⟩ := ht n K g d dim hn hK hg hd C hdetect q h hq hp hb
    exact ⟨(logicalImage_finite_iff C q h).1 hf, hnd⟩
  · intro ht n K g d dim hn hK hg hd C hdetect q h hq hp hb
    obtain ⟨hf, hnd⟩ := ht n K g d dim hn hK hg hd C hdetect q h hq hp hb
    exact ⟨(logicalImage_finite_iff C q h).2 hf, hnd⟩

theorem theoremOne_proved : TheoremOne :=
  theoremOne_iff_original.mpr Manuscript.theoremOnePositive_proved

/-- Current manuscript Theorem 2: positive minimum and a continuous subgroup.
There is no assumed zero-budget finiteness or pointwise angle-minimality premise. -/
def TheoremTwo : Prop :=
  ∀ (n k d q : ℕ), 1 ≤ k → 2 ≤ d → 2 ≤ q →
    ∀ C : Code n (fun _ => 2) (2 ^ k) 1,
      IsStabilizer C → HasActualDistance C d →
        hInfinityPositive C q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
          ContinuousLogicalSubgroup C q (Arithmetic.criticalDepth q d)

theorem theoremTwo_iff_original : TheoremTwo ↔ Manuscript.theoremTwoPositive := by
  constructor
  · intro ht n k d q hk hd hq C hs hdist
    obtain ⟨hm, hc⟩ := ht n k d q hk hd hq C hs hdist
    refine ⟨?_, (continuousLogicalSubgroup_iff C q _).1 hc⟩
    rw [← hInfinityPositive_eq_original C q]
    exact hm
  · intro ht n k d q hk hd hq C hs hdist
    obtain ⟨hm, hc⟩ := ht n k d q hk hd hq C hs hdist
    refine ⟨?_, (continuousLogicalSubgroup_iff C q _).2 hc⟩
    rw [hInfinityPositive_eq_original C q]
    exact hm

theorem theoremTwo_proved : TheoremTwo :=
  theoremTwo_iff_original.mpr Manuscript.theoremTwoPositive_proved

end CriticalDepth.ReviewIntegration
end -- explicit closure of the original file-level noncomputable section
end Merged_IntegratedStatements

/- LocalityBridges -/
section Merged_LocalityBridges
/-!
# Local unitary matrices and the full physical register

The existing support predicate embeds a local matrix with the identity on the
complement. A fixed complementary basis assignment shows that this embedding
is injective whenever the physical basis is nonempty. Consequently, requiring
the embedded matrix to be unitary is equivalent to requiring the local matrix
to be unitary. The code-based versions derive nonemptiness from the original
encoding assumptions rather than adding a hypothesis to either main theorem.
-/

noncomputable section

namespace CriticalDepth.Manuscript.ReviewBridges

open Matrix

variable {n K g q h : ℕ} {dim : Fin n → ℕ}

/-- Fill the complementary sites using one fixed physical basis assignment. -/
def fillLocalWith (S : Finset (Fin n)) (base : PhysicalBasis n dim)
    (x : LocalBasis dim S) : PhysicalBasis n dim := by
  classical
  exact fun i => if hi : i ∈ S then x ⟨i, hi⟩ else base i

theorem fillLocalWith_restrict (S : Finset (Fin n))
    (base : PhysicalBasis n dim) (x : LocalBasis dim S) :
    (fun i : S => fillLocalWith S base x i.val) = x := by
  classical
  funext i
  simp [fillLocalWith, i.property]

/-- Equal complementary assignments expose the original local matrix entry. -/
theorem localEmbed_apply_fill (S : Finset (Fin n))
    (base : PhysicalBasis n dim) (A : Operator (LocalBasis dim S))
    (x y : LocalBasis dim S) :
    localEmbed S A (fillLocalWith S base x) (fillLocalWith S base y) = A x y := by
  classical
  have houtside : ∀ i, i ∉ S →
      fillLocalWith S base x i = fillLocalWith S base y i := by
    intro i hi
    simp [fillLocalWith, hi]
  change (if ∀ i, i ∉ S → fillLocalWith S base x i = fillLocalWith S base y i then
      A (fun i : S => fillLocalWith S base x i.val)
        (fun i : S => fillLocalWith S base y i.val) else 0) = A x y
  rw [if_pos houtside, fillLocalWith_restrict, fillLocalWith_restrict]

theorem localEmbed_injective [Nonempty (PhysicalBasis n dim)]
    (S : Finset (Fin n)) :
    Function.Injective (localEmbed S :
      Operator (LocalBasis dim S) → Operator (PhysicalBasis n dim)) := by
  classical
  let base : PhysicalBasis n dim := Classical.choice inferInstance
  intro A B hAB
  ext x y
  have hentry := congrArg
    (fun M : Operator (PhysicalBasis n dim) =>
      M (fillLocalWith S base x) (fillLocalWith S base y)) hAB
  simpa only [localEmbed_apply_fill] using hentry

/-- Embedding a local unitary always gives a unitary on the full register. -/
theorem localEmbed_isUnitary (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) (hA : IsUnitary A) :
    IsUnitary (localEmbed S A) := by
  classical
  have hstar : localEmbed S (star A) = star (localEmbed S A) :=
    localEmbed_conjTranspose S A
  constructor
  · calc
      star (localEmbed S A) * localEmbed S A = localEmbed S (star A * A) := by
        rw [localEmbed_mul, hstar]
      _ = localEmbed S 1 := congrArg (localEmbed S) hA.1
      _ = 1 := localEmbed_one S
  · calc
      localEmbed S A * star (localEmbed S A) = localEmbed S (A * star A) := by
        rw [localEmbed_mul, hstar]
      _ = localEmbed S 1 := congrArg (localEmbed S) hA.2
      _ = 1 := localEmbed_one S

theorem localEmbed_isUnitary_iff [Nonempty (PhysicalBasis n dim)]
    (S : Finset (Fin n)) (A : Operator (LocalBasis dim S)) :
    IsUnitary (localEmbed S A) ↔ IsUnitary A := by
  classical
  constructor
  · intro hU
    have hstar : localEmbed S (star A) = star (localEmbed S A) :=
      localEmbed_conjTranspose S A
    constructor
    · apply localEmbed_injective S
      rw [localEmbed_mul, hstar, localEmbed_one]
      exact hU.1
    · apply localEmbed_injective S
      rw [localEmbed_mul, hstar, localEmbed_one]
      exact hU.2
  · exact localEmbed_isUnitary S A

theorem localEmbed_injective_of_code (C : Code n dim K g)
    (hK : 2 ≤ K) (hg : 1 ≤ g) (S : Finset (Fin n)) :
    Function.Injective (localEmbed S :
      Operator (LocalBasis dim S) → Operator (PhysicalBasis n dim)) := by
  letI : Nonempty (PhysicalBasis n dim) := code_physicalBasis_nonempty C hK hg
  exact localEmbed_injective S

theorem localEmbed_isUnitary_iff_of_code (C : Code n dim K g)
    (hK : 2 ≤ K) (hg : 1 ≤ g) (S : Finset (Fin n))
    (A : Operator (LocalBasis dim S)) :
    IsUnitary (localEmbed S A) ↔ IsUnitary A := by
  letI : Nonempty (PhysicalBasis n dim) := code_physicalBasis_nonempty C hK hg
  exact localEmbed_isUnitary_iff S A

/-- The supported-unitary gate representation has exactly the local-unitary witnesses. -/
theorem supportedUnitary_iff_localUnitary [Nonempty (PhysicalBasis n dim)]
    (S : Finset (Fin n)) (U : Operator (PhysicalBasis n dim)) :
    (SupportedOn U S ∧ IsUnitary U) ↔
      ∃ A : Operator (LocalBasis dim S), IsUnitary A ∧ U = localEmbed S A := by
  classical
  constructor
  · rintro ⟨⟨A, hA⟩, hU⟩
    refine ⟨A, ?_, hA⟩
    apply (localEmbed_isUnitary_iff S A).mp
    rw [← hA]
    exact hU
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, rfl⟩, localEmbed_isUnitary S A hA⟩

theorem supportedUnitary_iff_localUnitary_of_code (C : Code n dim K g)
    (hK : 2 ≤ K) (hg : 1 ≤ g) (S : Finset (Fin n))
    (U : Operator (PhysicalBasis n dim)) :
    (SupportedOn U S ∧ IsUnitary U) ↔
      ∃ A : Operator (LocalBasis dim S), IsUnitary A ∧ U = localEmbed S A := by
  letI : Nonempty (PhysicalBasis n dim) := code_physicalBasis_nonempty C hK hg
  exact supportedUnitary_iff_localUnitary S U

theorem arbitraryLayerEval_isUnitary (L : ArbitraryLayer n dim q) :
    IsUnitary L.eval := by
  classical
  unfold ArbitraryLayer.eval listGateEval
  apply matrixList_prod_isUnitary
  intro U hU
  have hU' : U ∈ L.gates.map ListGate.gate := by
    simpa only [List.mem_reverse] using hU
  obtain ⟨G, _hG, rfl⟩ := List.mem_map.mp hU'
  exact G.unitary

/-- Arbitrary finite gate lists evaluate to genuine physical unitary matrices. -/
theorem arbitraryCircuitEval_isUnitary (c : ArbitraryCircuit n dim q h) :
    IsUnitary (arbitraryCircuitEval c) := by
  classical
  unfold arbitraryCircuitEval
  apply matrixList_prod_isUnitary
  intro U hU
  have hU' : ∃ i, (c i).eval = U := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hU
  obtain ⟨i, rfl⟩ := hU'
  exact arbitraryLayerEval_isUnitary (c i)

end CriticalDepth.Manuscript.ReviewBridges

end
end Merged_LocalityBridges

/- SemanticBridges -/
section Merged_SemanticBridges
/-!
# Notational bridges for the semantic review

These lemmas connect the closure formulation of nondensity and unitary-valued
one-parameter families with the integrated statements. They make no generic
Hilbert-space transport or U(1)-isomorphism claim.
-/

noncomputable section

namespace CriticalDepth.ReviewIntegration.SemanticBridges

variable {n K g : ℕ} {dim : Fin n → ℕ}

/-- Mathlib's `dense_iff_closure_eq` is in Topology/Closure.lean, at the pinned revision. -/
theorem not_dense_iff_closure_ne_univ {X : Type*} [TopologicalSpace X] (S : Set X) :
    (¬ Dense S) ↔ closure S ≠ Set.univ :=
  not_congr (dense_iff_closure_eq (s := S))

/-- The same continuous real-parameter family, with its codomain explicitly
restricted to genuine unitaries carrying the matrix subtype topology. -/
def UnitaryValuedContinuousLogicalSubgroup
    (C : Code n (fun _ => 2) K 1) (q h : ℕ) : Prop :=
  ∃ F : ℝ → UnitaryOperator (Fin K), Continuous F ∧
    (F 0).val = 1 ∧
    (∀ s t, (F (s + t)).val = (F s).val * (F t).val) ∧
    (∃ t, ¬ ProjectivelyEquivalent (F t).val 1) ∧
    (∀ t, unitaryProjectiveClass (F t) ∈ logicalImagePU C q h)

theorem continuousLogicalSubgroup_iff_unitaryValued
    (C : Code n (fun _ => 2) K 1) (q h : ℕ) :
    ContinuousLogicalSubgroup C q h ↔ UnitaryValuedContinuousLogicalSubgroup C q h := by
  constructor
  · rintro ⟨W, hW, hc, hz, ha, hn, hm⟩
    exact ⟨fun t => ⟨W t, hW t⟩, hc.subtype_mk hW, hz, ha, hn, hm⟩
  · rintro ⟨F, hF, hz, ha, hn, hm⟩
    refine ⟨fun t => (F t).val, fun t => (F t).property,
      continuous_subtype_val.comp hF, hz, ha, hn, ?_⟩
    intro t
    simpa using hm t

/-- An undetectable operator cannot be supported on any smaller set. Actual
distance supplies exactly this detection property and such a witness. -/
theorem undetectable_support_card_ge (C : Code n dim K g) (d : ℕ)
    (hdetect : DetectsBelow C d) (O : Operator (RegisterBasis n dim))
    (hbad : ¬ GaugeOnly C O) (T : Finset (Fin n)) (hT : SupportedOn O T) :
    d ≤ T.card := by
  by_contra hcard
  have hsmall : T.card < d := by omega
  exact hbad (hdetect T hsmall O hT)

end CriticalDepth.ReviewIntegration.SemanticBridges

end
end Merged_SemanticBridges

/- MathlibProjectiveUnitary -/
section Merged_MathlibProjectiveUnitary
/-!
The foundational carriers and their algebraic/topological structures in this
file are Mathlib's matrix unitary group and quotient group.  The only newly
specified subgroup is the scalar-phase subgroup of that existing group.

The old phase quotient occurs solely as the codomain of a proved bridge, so
the previously accepted finiteness and circuit arguments can be transported.
No group or topology is installed on an ad hoc foundational carrier.
-/

noncomputable section

namespace CriticalDepth.ReviewV2

universe u

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

/-- Mathlib's unitary functor applied to the scalar star-algebra map. -/
def scalarPhaseHom : unitary ℂ →* Matrix.unitaryGroup ι ℂ :=
  (Unitary.map (StarMonoidHom.ofClass
    (StarAlgHom.ofId ℂ (Matrix ι ι ℂ)))).toMonoidHom

@[simp] theorem scalarPhaseHom_val (z : unitary ℂ) :
    ((scalarPhaseHom ι z : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
      (z : ℂ) • (1 : Matrix ι ι ℂ) := by
  change algebraMap ℂ (Matrix ι ι ℂ) (z : ℂ) = _
  simp only [Algebra.algebraMap_eq_smul_one]

/-- The subgroup of scalar unitary matrices, using Mathlib's range operation. -/
def scalarPhaseSubgroup : Subgroup (Matrix.unitaryGroup ι ℂ) :=
  (scalarPhaseHom ι).range

theorem mem_scalarPhaseSubgroup_iff (U : Matrix.unitaryGroup ι ℂ) :
    U ∈ scalarPhaseSubgroup ι ↔
      ProjectivelyEquivalent (U : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) := by
  change (∃ z : unitary ℂ, scalarPhaseHom ι z = U) ↔ _
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : ℂ), z.property.1, scalarPhaseHom_val ι z⟩
  · rintro ⟨z, hz, hU⟩
    let w : unitary ℂ := ⟨z, hz, by simpa only [mul_comm] using hz⟩
    refine ⟨w, Subtype.ext ?_⟩
    exact (scalarPhaseHom_val ι w).trans hU.symm

theorem scalarPhaseSubgroup_le_center :
    scalarPhaseSubgroup ι ≤ Subgroup.center (Matrix.unitaryGroup ι ℂ) := by
  intro U hU
  rcases (mem_scalarPhaseSubgroup_iff ι U).mp hU with ⟨z, _, hU⟩
  rw [Subgroup.mem_center_iff]
  intro V
  apply Subtype.ext
  change (V : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) =
    (U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)
  rw [hU]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

instance scalarPhaseSubgroup_normal : (scalarPhaseSubgroup ι).Normal :=
  Subgroup.normal_of_le_center (scalarPhaseSubgroup_le_center ι)

/-- The genuine Mathlib quotient group, with its native quotient topology. -/
abbrev PU := Matrix.unitaryGroup ι ℂ ⧸ scalarPhaseSubgroup ι

/-- Mathlib's canonical quotient-group homomorphism. -/
def projectiveMk : Matrix.unitaryGroup ι ℂ →* PU ι :=
  QuotientGroup.mk' (scalarPhaseSubgroup ι)

theorem continuous_projectiveMk :
    Continuous (projectiveMk (ι := ι) : Matrix.unitaryGroup ι ℂ → PU ι) :=
  QuotientGroup.continuous_mk

/-- The native matrix-unitary membership predicate is exactly the old
two-sided inverse predicate; this is a definitional bridge. -/
theorem isUnitary_iff_mem_unitaryGroup (U : Matrix ι ι ℂ) :
    IsUnitary U ↔ U ∈ Matrix.unitaryGroup ι ℂ := Iff.rfl

theorem leftRel_iff_phase (U V : Matrix.unitaryGroup ι ℂ) :
    QuotientGroup.leftRel (scalarPhaseSubgroup ι) U V ↔
      ProjectivelyEquivalent (U : Matrix ι ι ℂ) (V : Matrix ι ι ℂ) := by
  rw [QuotientGroup.leftRel_apply, mem_scalarPhaseSubgroup_iff]
  change ProjectivelyEquivalent
    (star (U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) 1 ↔ _
  constructor
  · rintro ⟨z, hz, hUV⟩
    apply projectivelyEquivalent_symm
    refine ⟨z, hz, ?_⟩
    calc
      (V : Matrix ι ι ℂ) =
          (U : Matrix ι ι ℂ) * (star (U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) := by
        rw [← mul_assoc, U.property.2, one_mul]
      _ = (U : Matrix ι ι ℂ) * (z • (1 : Matrix ι ι ℂ)) := by rw [hUV]
      _ = z • (U : Matrix ι ι ℂ) := by rw [mul_smul_comm, mul_one]
  · rintro ⟨z, hz, hUV⟩
    refine ⟨star z, by simpa only [star_star, mul_comm] using hz, ?_⟩
    rw [hUV]
    simp only [star_smul, smul_mul_assoc, V.property.1]

theorem projectiveMk_eq_iff (U V : Matrix.unitaryGroup ι ℂ) :
    projectiveMk (ι := ι) U = projectiveMk (ι := ι) V ↔
      ProjectivelyEquivalent (U : Matrix ι ι ℂ) (V : Matrix ι ι ℂ) := by
  change ((U : PU ι) = (V : PU ι)) ↔ _
  rw [QuotientGroup.eq]
  simpa only [QuotientGroup.leftRel_apply] using leftRel_iff_phase ι U V

/-- The quotient relations agree under the identity on the definitionally
equal native and old unitary subtypes.  Mathlib transports the topology. -/
def puHomeomorphOld : PU ι ≃ₜ CriticalDepth.ProjectiveUnitary ι :=
  Homeomorph.Quotient.congrRight (leftRel_iff_phase ι)

@[simp] theorem puHomeomorphOld_mk (U : Matrix.unitaryGroup ι ℂ) :
    puHomeomorphOld ι (projectiveMk (ι := ι) U) =
      CriticalDepth.unitaryProjectiveClass U := rfl

theorem isClosed_scalarPhaseSubgroup [Nonempty ι] :
    IsClosed (scalarPhaseSubgroup ι : Set (Matrix.unitaryGroup ι ℂ)) := by
  have hset : (scalarPhaseSubgroup ι : Set (Matrix.unitaryGroup ι ℂ)) =
      {U : CriticalDepth.UnitaryOperator ι |
        ProjectivelyEquivalent U.val (1 : Matrix ι ι ℂ)} := by
    ext U
    exact mem_scalarPhaseSubgroup_iff ι U
  rw [hset]
  exact CriticalDepth.isClosed_unitary_phase_fiber
    (⟨1, by constructor <;> simp⟩ : CriticalDepth.UnitaryOperator ι)

/-- Hausdorffness is supplied by the native topological-group quotient
instances after the scalar subgroup's closedness has been proved. -/
instance puT2Space [Nonempty ι] : T2Space (PU ι) := by
  letI : IsClosed (scalarPhaseSubgroup ι : Set (Matrix.unitaryGroup ι ℂ)) :=
    isClosed_scalarPhaseSubgroup ι
  infer_instance

/-- A compatibility map into the old matrix-phase quotient; the new main
statements can take their images directly in the native quotient group. -/
def puToProjectiveOperator : PU ι → CriticalDepth.ProjectiveOperator ι :=
  CriticalDepth.projectiveUnitaryToOperator ι ∘ puHomeomorphOld ι

@[simp] theorem puToProjectiveOperator_mk (U : Matrix.unitaryGroup ι ℂ) :
    puToProjectiveOperator ι (projectiveMk (ι := ι) U) =
      CriticalDepth.projectiveClass (U : Matrix ι ι ℂ) := rfl

theorem puToProjectiveOperator_injective :
    Function.Injective (puToProjectiveOperator ι) :=
  CriticalDepth.projectiveUnitaryToOperator_injective.comp (puHomeomorphOld ι).injective

end CriticalDepth.ReviewV2
end -- explicit closure of the original file-level noncomputable section
end Merged_MathlibProjectiveUnitary

/- PauliRowAction -/
section Merged_PauliRowAction
/-!
# Sparse row action of a tensor Pauli matrix

Each row has exactly one potentially nonzero entry. The theorem below reduces
left multiplication of an arbitrary rectangular complex matrix to evaluation
at the flipped physical basis word. All physical tensor factors are retained.
In particular, the row coefficients of `Y` are `-I` at zero and `I` at one,
matching the actual matrix convention in `SinglePauli.matrix`.
-/

noncomputable section

namespace CriticalDepth.ReviewV2.PauliRowAction

open Matrix CriticalDepth.Manuscript
open scoped BigOperators

def singleFlip (p : SinglePauli) (x : Fin 2) : Fin 2 :=
  match p with
  | .I | .Z => x
  | .X | .Y => 1 - x

def singleCoefficient (p : SinglePauli) (x : Fin 2) : ℂ :=
  match p with
  | .I | .X => 1
  | .Y => if x = 0 then -Complex.I else Complex.I
  | .Z => if x = 0 then 1 else -1

def flipWord {n : ℕ} (p : Fin n → SinglePauli) (x : QubitBasis n) : QubitBasis n :=
  fun i => singleFlip (p i) (x i)

def rowCoefficient {n : ℕ} (p : Fin n → SinglePauli) (x : QubitBasis n) : ℂ :=
  ∏ i : Fin n, singleCoefficient (p i) (x i)

theorem singlePauli_row (p : SinglePauli) (x y : Fin 2) :
    p.matrix x y = if y = singleFlip p x then singleCoefficient p x else 0 := by
  cases p <;> fin_cases x <;> fin_cases y <;>
    norm_num [SinglePauli.matrix, singleFlip, singleCoefficient]

theorem pauliMatrix_row {n : ℕ} (p : Fin n → SinglePauli)
    (x y : QubitBasis n) :
    pauliMatrix 0 p x y = if y = flipWord p x then rowCoefficient p x else 0 := by
  classical
  unfold pauliMatrix
  simp only [Fin.val_zero, pow_zero, one_mul]
  by_cases h : y = flipWord p x
  · subst y
    simp [singlePauli_row, flipWord, rowCoefficient]
  · rw [if_neg h]
    have hex : ∃ i : Fin n, y i ≠ singleFlip (p i) (x i) := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [singlePauli_row, if_neg hi]

/-- A tensor Pauli acts on any rectangular matrix by a single row lookup.
No finite enumeration of physical matrix columns is needed by a caller. -/
theorem pauliMatrix_mul_apply {n : ℕ} {κ : Type*}
    (p : Fin n → SinglePauli) (F : Matrix (QubitBasis n) κ ℂ)
    (x : QubitBasis n) (j : κ) :
    (pauliMatrix 0 p * F) x j = rowCoefficient p x * F (flipWord p x) j := by
  classical
  simp only [Matrix.mul_apply, pauliMatrix_row, ite_mul, zero_mul]
  simp

end CriticalDepth.ReviewV2.PauliRowAction
end -- explicit closure of the original file-level noncomputable section
end Merged_PauliRowAction

/- RotationPeriods -/
section Merged_RotationPeriods
/-!
# Exponential and exact projective periods of an involution rotation

The exponential below is Mathlib's `NormedSpace.exp` on complex matrices.
The unitary-valued rotation uses Mathlib's `Matrix.unitaryGroup` directly.
The exact kernel statement is about equality modulo one scalar phase; it is
stronger than merely exhibiting a nonconstant continuous real-parameter map.
-/

noncomputable section

namespace CriticalDepth.ReviewV2

open Matrix
open scoped Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem involution_pow_even {P : Operator ι} (hP : P * P = 1) (k : ℕ) :
    P ^ (2 * k) = 1 := by
  rw [pow_mul, pow_two, hP, one_pow]

theorem involution_pow_odd {P : Operator ι} (hP : P * P = 1) (k : ℕ) :
    P ^ (2 * k + 1) = P := by
  rw [pow_succ, involution_pow_even hP, one_mul]

theorem imaginary_scalar_pow_even (t : ℝ) (k : ℕ) :
    (Complex.I * (t : ℂ)) ^ (2 * k) = (-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k) := by
  have hI : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
    rw [pow_mul, pow_two, Complex.I_mul_I]
  rw [mul_pow, hI]

theorem imaginary_scalar_pow_odd (t : ℝ) (k : ℕ) :
    (Complex.I * (t : ℂ)) ^ (2 * k + 1) =
      ((-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k + 1)) * Complex.I := by
  rw [pow_succ, imaginary_scalar_pow_even, pow_succ]
  ring

/-- The even and odd power series give the actual Mathlib matrix exponential. -/
theorem exp_involution_eq_rotation {P : Operator ι} (hP : P * P = 1) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • P) = rotation P t := by
  let Q : Operator ι := (Complex.I * (t : ℂ)) • P
  have hc : HasSum (fun k : ℕ =>
      ((-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)))
      (Real.cos t : ℂ) := by
    simpa only [Complex.ofReal_cos] using Complex.hasSum_cos (t : ℂ)
  have hs : HasSum (fun k : ℕ =>
      ((-1 : ℂ) ^ k * (t : ℂ) ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)))
      (Real.sin t : ℂ) := by
    simpa only [Complex.ofReal_sin] using Complex.hasSum_sin (t : ℂ)
  have heven : HasSum (fun k : ℕ => ((2 * k)! : ℂ)⁻¹ • Q ^ (2 * k))
      ((Real.cos t : ℂ) • (1 : Operator ι)) := by
    convert hc.smul_const (1 : Operator ι) using 1
    funext k
    dsimp only [Q]
    rw [smul_pow, involution_pow_even hP, imaginary_scalar_pow_even, smul_smul]
    congr 1
    ring
  have hodd : HasSum (fun k : ℕ => ((2 * k + 1)! : ℂ)⁻¹ • Q ^ (2 * k + 1))
      ((Real.sin t : ℂ) • (Complex.I • P)) := by
    convert hs.smul_const (Complex.I • P) using 1
    funext k
    dsimp only [Q]
    rw [smul_pow, involution_pow_odd hP, imaginary_scalar_pow_odd,
      smul_smul, smul_smul]
    congr 1
    ring
  have hsum : HasSum (fun k : ℕ => (k ! : ℂ)⁻¹ • Q ^ k)
      ((Real.cos t : ℂ) • (1 : Operator ι) +
        (Real.sin t : ℂ) • (Complex.I • P)) :=
    HasSum.even_add_odd heven hodd
  have hsum' : HasSum (fun k : ℕ => (k ! : ℂ)⁻¹ • Q ^ k) (rotation P t) := by
    simpa only [rotation, affine, smul_smul, mul_comm (Real.sin t : ℂ) Complex.I]
      using hsum
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact hsum'.tsum_eq

theorem rotation_eq_exp_involution {P : Operator ι} (hP : P * P = 1) (t : ℝ) :
    rotation P t = NormedSpace.exp ((Complex.I * (t : ℂ)) • P) :=
  (exp_involution_eq_rotation hP t).symm

theorem rotation_projectivelyEquivalent_one_iff_sin_eq_zero
    {P : Operator ι} (hP : ¬ IsScalar P) (t : ℝ) :
    ProjectivelyEquivalent (rotation P t) 1 ↔ Real.sin t = 0 := by
  constructor
  · rintro ⟨z, _hz, hrotation⟩
    have haffine : affine P (Real.cos t : ℂ) (Complex.I * (Real.sin t : ℂ)) =
        affine P z 0 := by
      simpa only [rotation, affine, zero_smul, add_zero] using hrotation
    have hcoefficient := (affine_coefficients_unique hP haffine).2
    have hsin : (Real.sin t : ℂ) = 0 :=
      (mul_eq_zero.mp hcoefficient).resolve_left Complex.I_ne_zero
    exact_mod_cast hsin
  · intro hsin
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with hcos | hcos
    · refine ⟨1, by simp, ?_⟩
      simp [rotation, affine, hsin, hcos]
    · refine ⟨-1, by simp, ?_⟩
      simp [rotation, affine, hsin, hcos]

/-- The projective kernel is exactly the integer multiples of pi. -/
theorem rotation_projectivelyEquivalent_one_iff
    {P : Operator ι} (hP : ¬ IsScalar P) (t : ℝ) :
    ProjectivelyEquivalent (rotation P t) 1 ↔
      ∃ k : ℤ, t = (k : ℝ) * Real.pi := by
  rw [rotation_projectivelyEquivalent_one_iff_sin_eq_zero hP]
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact Real.sin_int_mul_pi k

/-- These and only these real numbers are projective periods. -/
theorem rotation_projective_period_iff
    {P : Operator ι} (hP : P * P = 1) (hnonscalar : ¬ IsScalar P) (p : ℝ) :
    Function.Periodic (fun t : ℝ => projectiveClass (rotation P t)) p ↔
      ∃ k : ℤ, p = (k : ℝ) * Real.pi := by
  constructor
  · intro hperiod
    have heq : projectiveClass (rotation P p) = projectiveClass (1 : Operator ι) := by
      simpa only [zero_add, rotation_zero] using hperiod 0
    exact (rotation_projectivelyEquivalent_one_iff hnonscalar p).mp (Quotient.exact heq)
  · intro hp
    obtain ⟨z, hz, hrotation⟩ :=
      (rotation_projectivelyEquivalent_one_iff hnonscalar p).mpr hp
    intro t
    apply Quotient.sound
    refine ⟨z, hz, ?_⟩
    rw [rotation_add hP, hrotation, Matrix.mul_smul, Matrix.mul_one]

theorem rotation_projective_period_pi
    {P : Operator ι} (hP : P * P = 1) (hnonscalar : ¬ IsScalar P) :
    Function.Periodic (fun t : ℝ => projectiveClass (rotation P t)) Real.pi :=
  (rotation_projective_period_iff hP hnonscalar Real.pi).mpr ⟨1, by simp⟩

/-- Mathlib's unitary group packages the already proved rotation matrix. -/
def unitaryRotation (P : Operator ι) (hself : star P = P) (hsq : P * P = 1)
    (t : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨rotation P t, rotation_isUnitary hself hsq t⟩

theorem continuous_unitaryRotation (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) :
    Continuous (unitaryRotation P hself hsq) :=
  (continuous_rotation P).subtype_mk _

end CriticalDepth.ReviewV2

end
end Merged_RotationPeriods

/- CircleRotations -/
section Merged_CircleRotations
/-!
# A closed circle subgroup in Mathlib's projective unitary group

The domain is Mathlib's `Circle`, the ambient group is its native quotient
group `PU`, and the image is a Mathlib `MonoidHom.range` subgroup. No group
structure is reconstructed on the old matrix-phase quotient.

The representative `(z+1)/2 * I + (z-1)/2 * P` avoids choosing an argument or
a square root of `z`. At `z = Circle.exp (2*t)` it differs from `rotation P t`
by the scalar phase `Circle.exp t`. Its projective image is therefore exactly
the original real-parameter rotation image, not merely a containing subgroup.
-/

noncomputable section

namespace CriticalDepth.ReviewV2

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1
  simpa only [Circle.normSq_coe, Complex.ofReal_one] using
    (Complex.normSq_eq_conj_mul_self (z := (z : ℂ))).symm

def circleRotationMatrix (P : Operator ι) (z : Circle) : Operator ι :=
  affine P (((z : ℂ) + 1) / 2) (((z : ℂ) - 1) / 2)

theorem circleRotationMatrix_isUnitary {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (z : Circle) :
    IsUnitary (circleRotationMatrix P z) := by
  have ha : star (((z : ℂ) + 1) / 2) = (star (z : ℂ) + 1) / 2 := by simp
  have hb : star (((z : ℂ) - 1) / 2) = (star (z : ℂ) - 1) / 2 := by simp
  apply affine_isUnitary hself hsq
  · rw [ha, hb]
    linear_combination (1 / 2 : ℂ) * circle_star_mul_self z
  · rw [ha, hb]
    linear_combination (1 / 2 : ℂ) * circle_star_mul_self z

/-- A homomorphism into Mathlib's actual matrix unitary group. -/
def circleUnitaryHom (P : Operator ι) (hself : star P = P) (hsq : P * P = 1) :
    Circle →* Matrix.unitaryGroup ι ℂ where
  toFun z := ⟨circleRotationMatrix P z, circleRotationMatrix_isUnitary hself hsq z⟩
  map_one' := by
    apply Subtype.ext
    simp [circleRotationMatrix, affine]
  map_mul' z w := by
    apply Subtype.ext
    change circleRotationMatrix P (z * w) = circleRotationMatrix P z * circleRotationMatrix P w
    unfold circleRotationMatrix
    rw [affine_mul hsq]
    simp only [Circle.coe_mul]
    congr 1 <;> ring

def circleProjectiveHom (P : Operator ι) (hself : star P = P) (hsq : P * P = 1) :
    Circle →* PU ι :=
  (projectiveMk (ι := ι)).comp (circleUnitaryHom P hself hsq)

theorem continuous_circleUnitaryHom (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) :
    Continuous (circleUnitaryHom P hself hsq : Circle → Matrix.unitaryGroup ι ℂ) := by
  apply Continuous.subtype_mk
  change Continuous (circleRotationMatrix P)
  unfold circleRotationMatrix affine
  fun_prop

theorem continuous_circleProjectiveHom (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) :
    Continuous (circleProjectiveHom P hself hsq : Circle → PU ι) :=
  (continuous_projectiveMk (ι := ι)).comp (continuous_circleUnitaryHom P hself hsq)

theorem circleProjectiveHom_injective {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hnonscalar : ¬ IsScalar P) :
    Function.Injective (circleProjectiveHom P hself hsq) := by
  intro z w hzw
  have hphase : ProjectivelyEquivalent (circleRotationMatrix P z) (circleRotationMatrix P w) :=
    (projectiveMk_eq_iff (ι := ι) _ _).mp hzw
  obtain ⟨c, _hc, hmatrix⟩ := hphase
  have haffine : affine P (((z : ℂ) + 1) / 2) (((z : ℂ) - 1) / 2) =
      affine P (c * (((w : ℂ) + 1) / 2)) (c * (((w : ℂ) - 1) / 2)) := by
    simpa only [circleRotationMatrix, affine, smul_add, smul_smul] using hmatrix
  obtain ⟨hzero, hone⟩ := affine_coefficients_unique hnonscalar haffine
  have hc : c = 1 := by
    linear_combination -hzero + hone
  rw [hc] at hzero
  apply Circle.ext
  linear_combination (2 : ℂ) * hzero

theorem nonempty_of_nonscalar {P : Operator ι} (hnonscalar : ¬ IsScalar P) : Nonempty ι := by
  classical
  by_contra hn
  letI : IsEmpty ι := ⟨fun i => hn ⟨i⟩⟩
  apply hnonscalar
  exact ⟨0, Subsingleton.elim _ _⟩

/-- The subgroup is Mathlib's native range subgroup. -/
def circleRotationSubgroup (P : Operator ι) (hself : star P = P) (hsq : P * P = 1) :
    Subgroup (PU ι) :=
  (circleProjectiveHom P hself hsq).range

theorem isClosed_circleRotationSubgroup {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hnonscalar : ¬ IsScalar P) :
    IsClosed (circleRotationSubgroup P hself hsq : Set (PU ι)) := by
  letI : Nonempty ι := nonempty_of_nonscalar hnonscalar
  change IsClosed (Set.range (circleProjectiveHom P hself hsq))
  exact ((continuous_circleProjectiveHom P hself hsq).isClosedEmbedding
    (circleProjectiveHom_injective hself hsq hnonscalar)).isClosed_range

/-- A genuine topological group isomorphism with the standard unit circle. -/
def circleRotationEquiv {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hnonscalar : ¬ IsScalar P) :
    Circle ≃ₜ* circleRotationSubgroup P hself hsq := by
  letI : Nonempty ι := nonempty_of_nonscalar hnonscalar
  let e : Circle ≃* circleRotationSubgroup P hself hsq :=
    MonoidHom.ofInjective (circleProjectiveHom_injective hself hsq hnonscalar)
  have he : Continuous (e : Circle → circleRotationSubgroup P hself hsq) :=
    (continuous_circleProjectiveHom P hself hsq).subtype_mk _
  let home := e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  exact { e with continuous_toFun := he, continuous_invFun := home.continuous_symm }

theorem circleRotationSubgroup_ne_bot {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hnonscalar : ¬ IsScalar P) :
    circleRotationSubgroup P hself hsq ≠ ⊥ := by
  intro hbot
  have hmem : circleProjectiveHom P hself hsq (-1) ∈ circleRotationSubgroup P hself hsq :=
    ⟨-1, rfl⟩
  rw [hbot] at hmem
  have heq : circleProjectiveHom P hself hsq (-1) = circleProjectiveHom P hself hsq 1 := by
    simpa only [Subgroup.mem_bot, map_one] using hmem
  have hcircle := circleProjectiveHom_injective hself hsq hnonscalar heq
  have hcomplex := congrArg (fun z : Circle => (z : ℂ)) hcircle
  norm_num at hcomplex

def projectiveRotation (P : Operator ι) (hself : star P = P) (hsq : P * P = 1)
    (t : ℝ) : PU ι :=
  projectiveMk (ι := ι) (unitaryRotation P hself hsq t)

theorem projectiveRotation_eq_one_iff {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hnonscalar : ¬ IsScalar P) (t : ℝ) :
    projectiveRotation P hself hsq t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) * Real.pi := by
  unfold projectiveRotation
  have hone : projectiveMk (ι := ι) (1 : Matrix.unitaryGroup ι ℂ) = 1 := map_one _
  rw [← hone, projectiveMk_eq_iff]
  exact rotation_projectivelyEquivalent_one_iff hnonscalar t

theorem circleRotationMatrix_exp_two_mul (P : Operator ι) (t : ℝ) :
    circleRotationMatrix P (Circle.exp (2 * t)) = (Circle.exp t : ℂ) • rotation P t := by
  have hexp : (Circle.exp (2 * t) : ℂ) = (Circle.exp t : ℂ) ^ 2 := by
    rw [two_mul, Circle.exp_add, Circle.coe_mul, pow_two]
  have he : (Circle.exp t : ℂ) = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
    ring
  have htrig : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hI : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  have ha : (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ 2 + 1) / 2 =
      ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) * (Real.cos t : ℂ) := by
    linear_combination -(1 / 2 : ℂ) * htrig + ((Real.sin t : ℂ) ^ 2 / 2) * hI
  have hb : (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ 2 - 1) / 2 =
      ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) *
        (Complex.I * (Real.sin t : ℂ)) := by
    linear_combination (1 / 2 : ℂ) * htrig - ((Real.sin t : ℂ) ^ 2 / 2) * hI
  unfold circleRotationMatrix
  rw [hexp, he, ha, hb]
  simp only [rotation, affine, smul_add, smul_smul]

theorem circleProjectiveHom_exp_two_mul (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) (t : ℝ) :
    circleProjectiveHom P hself hsq (Circle.exp (2 * t)) = projectiveRotation P hself hsq t := by
  apply (projectiveMk_eq_iff (ι := ι) _ _).mpr
  exact ⟨(Circle.exp t : ℂ), circle_star_mul_self _, circleRotationMatrix_exp_two_mul P t⟩

/-- The closed circle subgroup is exactly the original real-parameter image. -/
theorem mem_circleRotationSubgroup_iff (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) (x : PU ι) :
    x ∈ circleRotationSubgroup P hself hsq ↔
      ∃ t : ℝ, projectiveRotation P hself hsq t = x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine ⟨a / 2, ?_⟩
    have hangle : 2 * (a / 2) = a := by ring
    simpa only [hangle] using (circleProjectiveHom_exp_two_mul P hself hsq (a / 2)).symm
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * t), circleProjectiveHom_exp_two_mul P hself hsq t⟩

theorem circleRotationSubgroup_subset_of_rotation_mem (P : Operator ι)
    (hself : star P = P) (hsq : P * P = 1) (S : Set (PU ι))
    (hmem : ∀ t : ℝ, projectiveRotation P hself hsq t ∈ S) :
    (circleRotationSubgroup P hself hsq : Set (PU ι)) ⊆ S := by
  intro x hx
  obtain ⟨t, rfl⟩ := (mem_circleRotationSubgroup_iff P hself hsq x).mp hx
  exact hmem t

/-- An independent closed-circle target with its exact real-parameter image. -/
theorem exists_closed_circle_rotation_subgroup {P : Operator ι}
    (hself : star P = P) (hsq : P * P = 1) (hnonscalar : ¬ IsScalar P) :
    ∃ S : Subgroup (PU ι), IsClosed (S : Set (PU ι)) ∧ S ≠ ⊥ ∧
      Nonempty (Circle ≃ₜ* S) ∧
      ∀ x : PU ι, x ∈ S ↔ ∃ t : ℝ, projectiveRotation P hself hsq t = x := by
  exact ⟨circleRotationSubgroup P hself hsq,
    isClosed_circleRotationSubgroup hself hsq hnonscalar,
    circleRotationSubgroup_ne_bot hself hsq hnonscalar,
    ⟨circleRotationEquiv hself hsq hnonscalar⟩,
    mem_circleRotationSubgroup_iff P hself hsq⟩

end CriticalDepth.ReviewV2

end
end Merged_CircleRotations

/- NativeCircuitModel -/
section Merged_NativeCircuitModel
/-!
Native finite-list circuits and their logical image.  The data carriers are
products, finite sets, lists, functions, matrices and Mathlib unitary groups.
Locality, arity and disjointness are predicates on those data.  The public
logical image takes a raw encoding matrix, not a custom code structure.

The legacy structures occur only in the adapters and proved image equality.
Neither an extra site nor an extra layer is introduced by an adapter.
-/

noncomputable section

namespace CriticalDepth.ReviewV2

open Matrix
open Manuscript
open scoped Classical Kronecker

abbrev NativeGateData (n : ℕ) (dim : Fin n → ℕ) :=
  Finset (Fin n) × Matrix.unitaryGroup (PhysicalBasis n dim) ℂ

abbrev NativeLayer (n : ℕ) (dim : Fin n → ℕ) := List (NativeGateData n dim)

abbrev NativeCircuit (n : ℕ) (dim : Fin n → ℕ) (r : ℕ) :=
  Fin r → NativeLayer n dim

variable {n K g q r h : ℕ} {dim : Fin n → ℕ}

def NativeGateAllowed (q : ℕ) (G : NativeGateData n dim) : Prop :=
  G.1.card ≤ q ∧ SupportedOn (dim := dim) G.2.val G.1

def NativeLayerAllowed (q : ℕ) (L : NativeLayer n dim) : Prop :=
  (∀ G ∈ L, NativeGateAllowed q G) ∧
    L.Pairwise (fun G H => Disjoint G.1 H.1)

def NativeCircuitAllowed (q : ℕ) (c : NativeCircuit n dim r) : Prop :=
  ∀ i, NativeLayerAllowed q (c i)

def nativeLayerEval (L : NativeLayer n dim) :
    Matrix.unitaryGroup (PhysicalBasis n dim) ℂ :=
  (L.map Prod.snd).reverse.prod

def nativeCircuitEval (c : NativeCircuit n dim r) :
    Matrix.unitaryGroup (PhysicalBasis n dim) ℂ :=
  (List.ofFn fun i => nativeLayerEval (c i)).reverse.prod

private theorem unitary_list_prod_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix.unitaryGroup ι ℂ)) :
    L.prod.val =
      (L.map fun U : Matrix.unitaryGroup ι ℂ => U.val).prod := by
  induction L with
  | nil => rfl
  | cons U L ih =>
      change U.val * L.prod.val =
        U.val * (L.map fun U : Matrix.unitaryGroup ι ℂ => U.val).prod
      exact congrArg (fun M : Matrix ι ι ℂ => U.val * M) ih

theorem nativeLayerEval_val (L : NativeLayer n dim) :
    (nativeLayerEval L).val =
      (L.map fun G : NativeGateData n dim => G.2.val).reverse.prod := by
  rw [nativeLayerEval, unitary_list_prod_val]
  simp only [List.map_reverse, List.map_map, Function.comp_def]

theorem nativeCircuitEval_val (c : NativeCircuit n dim r) :
    (nativeCircuitEval c).val =
      (List.ofFn fun i => (nativeLayerEval (c i)).val).reverse.prod := by
  rw [nativeCircuitEval, unitary_list_prod_val]
  simp only [List.map_reverse, List.map_ofFn, Function.comp_def]

/-- The image is specified directly in the native projective unitary group. -/
def nativeLogicalImage
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ) (q h : ℕ) :
    Set (PU (Fin K)) :=
  {a | ∃ r : ℕ, r ≤ h ∧ ∃ c : NativeCircuit n dim r,
    NativeCircuitAllowed q c ∧
    ∃ W : Matrix.unitaryGroup (Fin K) ℂ,
    ∃ Z : Matrix.unitaryGroup (Fin g) ℂ,
      (nativeCircuitEval c).val * V = V * (W.val ⊗ₖ Z.val) ∧
      projectiveMk (ι := Fin K) W = a}

def nativeToLegacyGate (G : NativeGateData n dim) (hG : NativeGateAllowed q G) :
    ListGate n dim q where
  support := G.1
  gate := G.2.val
  arity := hG.1
  locality := hG.2
  unitary := (isUnitary_iff_mem_unitaryGroup (PhysicalBasis n dim) G.2.val).mpr
    G.2.property

def nativeToLegacyGateList : (L : NativeLayer n dim) →
    (∀ G ∈ L, NativeGateAllowed q G) → List (ListGate n dim q)
  | [], _ => []
  | G :: L, hL =>
      nativeToLegacyGate G (hL G (by simp)) ::
        nativeToLegacyGateList L (fun H hH => hL H (by simp [hH]))

theorem nativeToLegacyGateList_support (L : NativeLayer n dim)
    (hL : ∀ G ∈ L, NativeGateAllowed q G) :
    (nativeToLegacyGateList L hL).map ListGate.support = L.map Prod.fst := by
  induction L with
  | nil => rfl
  | cons G L ih =>
      simp only [nativeToLegacyGateList, List.map_cons, nativeToLegacyGate]
      exact congrArg (List.cons G.1) (ih _)

theorem nativeToLegacyGateList_gate (L : NativeLayer n dim)
    (hL : ∀ G ∈ L, NativeGateAllowed q G) :
    (nativeToLegacyGateList L hL).map ListGate.gate =
      L.map (fun G : NativeGateData n dim => G.2.val) := by
  induction L with
  | nil => rfl
  | cons G L ih =>
      simp only [nativeToLegacyGateList, List.map_cons, nativeToLegacyGate]
      exact congrArg (List.cons G.2.val) (ih _)

def nativeToLegacyLayer (L : NativeLayer n dim) (hL : NativeLayerAllowed q L) :
    ArbitraryLayer n dim q where
  gates := nativeToLegacyGateList L hL.1
  disjoint := by
    have hp : ((nativeToLegacyGateList L hL.1).map ListGate.support).Pairwise
        Disjoint := by
      rw [nativeToLegacyGateList_support]
      exact List.pairwise_map.mpr hL.2
    exact List.pairwise_map.mp hp

theorem nativeToLegacyLayer_eval (L : NativeLayer n dim) (hL : NativeLayerAllowed q L) :
    (nativeToLegacyLayer L hL).eval = (nativeLayerEval L).val := by
  unfold ArbitraryLayer.eval listGateEval nativeToLegacyLayer
  rw [nativeToLegacyGateList_gate]
  exact (nativeLayerEval_val L).symm

def nativeToLegacyCircuit (c : NativeCircuit n dim r) (hc : NativeCircuitAllowed q c) :
    ArbitraryCircuit n dim q r :=
  fun i => nativeToLegacyLayer (c i) (hc i)

theorem nativeToLegacyCircuit_eval (c : NativeCircuit n dim r)
    (hc : NativeCircuitAllowed q c) :
    arbitraryCircuitEval (nativeToLegacyCircuit c hc) =
      (nativeCircuitEval c).val := by
  rw [nativeCircuitEval_val]
  simp only [arbitraryCircuitEval, nativeToLegacyCircuit, nativeToLegacyLayer_eval]

def legacyToNativeGate (G : ListGate n dim q) : NativeGateData n dim :=
  (G.support, ⟨G.gate,
    (isUnitary_iff_mem_unitaryGroup (PhysicalBasis n dim) G.gate).mp G.unitary⟩)

def legacyToNativeLayer (L : ArbitraryLayer n dim q) : NativeLayer n dim :=
  L.gates.map legacyToNativeGate

theorem legacyToNativeLayer_allowed (L : ArbitraryLayer n dim q) :
    NativeLayerAllowed q (legacyToNativeLayer L) := by
  constructor
  · intro G hG
    obtain ⟨H, _, rfl⟩ := List.mem_map.mp hG
    exact ⟨H.arity, H.locality⟩
  · exact List.pairwise_map.mpr L.disjoint

theorem legacyToNativeLayer_eval (L : ArbitraryLayer n dim q) :
    (nativeLayerEval (legacyToNativeLayer L)).val = L.eval := by
  rw [nativeLayerEval_val]
  simp only [legacyToNativeLayer, List.map_map, Function.comp_def, legacyToNativeGate]
  rfl

def legacyToNativeCircuit (c : ArbitraryCircuit n dim q r) : NativeCircuit n dim r :=
  fun i => legacyToNativeLayer (c i)

theorem legacyToNativeCircuit_allowed (c : ArbitraryCircuit n dim q r) :
    NativeCircuitAllowed q (legacyToNativeCircuit c) :=
  fun i => legacyToNativeLayer_allowed (c i)

theorem legacyToNativeCircuit_eval (c : ArbitraryCircuit n dim q r) :
    (nativeCircuitEval (legacyToNativeCircuit c)).val =
      arbitraryCircuitEval c := by
  rw [nativeCircuitEval_val]
  simp only [legacyToNativeCircuit, legacyToNativeLayer_eval, arbitraryCircuitEval]

/-- Both finite-list models have exactly the same projective logical image.
The encoding's isometry is supplied only for the legacy proof adapter. -/
theorem nativeLogicalImage_eq_preimage
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (hV : V.conjTranspose * V = 1) (q h : ℕ) :
    nativeLogicalImage V q h = puToProjectiveOperator (Fin K) ⁻¹'
      arbitraryLogicalImageAtMost (⟨V, hV⟩ : Code n dim K g) q h := by
  ext a
  constructor
  · rintro ⟨r, hr, c, hc, W, Z, heval, hclass⟩
    refine ⟨r, hr, nativeToLegacyCircuit c hc, W.val, ?_, ?_⟩
    · refine ⟨(isUnitary_iff_mem_unitaryGroup (Fin K) W.val).mpr W.property,
        Z.val, (isUnitary_iff_mem_unitaryGroup (Fin g) Z.val).mpr Z.property, ?_⟩
      change arbitraryCircuitEval (nativeToLegacyCircuit c hc) * V =
        V * (W.val ⊗ₖ Z.val)
      rw [nativeToLegacyCircuit_eval]
      exact heval
    · rw [← hclass, puToProjectiveOperator_mk]
  · rintro ⟨r, hr, c, W, hW, hclass⟩
    obtain ⟨hW, Z, hZ, heval⟩ := hW
    let W' : Matrix.unitaryGroup (Fin K) ℂ :=
      ⟨W, (isUnitary_iff_mem_unitaryGroup (Fin K) W).mp hW⟩
    let Z' : Matrix.unitaryGroup (Fin g) ℂ :=
      ⟨Z, (isUnitary_iff_mem_unitaryGroup (Fin g) Z).mp hZ⟩
    refine ⟨r, hr, legacyToNativeCircuit c, legacyToNativeCircuit_allowed c,
      W', Z', ?_, ?_⟩
    · rw [legacyToNativeCircuit_eval]
      exact heval
    · apply puToProjectiveOperator_injective
      simpa only [puToProjectiveOperator_mk] using hclass

end CriticalDepth.ReviewV2
end -- explicit closure of the original file-level noncomputable section
end Merged_NativeCircuitModel

/- NativeFiniteMain -/
section Merged_NativeFiniteMain
noncomputable section

namespace CriticalDepth.ReviewV2

open Matrix Manuscript
open scoped Kronecker

variable {n K g : ℕ} {dim : Fin n → ℕ}

def NativeGaugeOnly (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) ℂ) : Prop :=
  ∃ M : Matrix (Fin g) (Fin g) ℂ,
    V.conjTranspose * O * V = (1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ M

def NativeDetectsBelow (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d →
    ∀ O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) ℂ,
      SupportedOn O S → NativeGaugeOnly V O

def NativeActualDistance (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (d : ℕ) : Prop :=
  NativeDetectsBelow V d ∧ ∃ S : Finset (Fin n), S.card = d ∧
    ∃ O : Matrix (PhysicalBasis n dim) (PhysicalBasis n dim) ℂ,
      SupportedOn O S ∧ ¬ NativeGaugeOnly V O

def NativeStabilizer {k : ℕ}
    (V : Matrix (PhysicalBasis n (fun _ => 2)) (Fin (2 ^ k) × Fin 1) ℂ) : Prop :=
  ∃ S : Subgroup (Matrix.unitaryGroup (PhysicalBasis n (fun _ => 2)) ℂ),
    (∀ U ∈ S, IsPauli (n := n) U.val) ∧
    Set.range (fun v => V.mulVec v) =
      {v | ∀ U ∈ S, U.val.mulVec v = v}

theorem nativeDetectsBelow_iff_legacy
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (hV : V.conjTranspose * V = 1) (d : ℕ) :
    NativeDetectsBelow V d ↔ DetectsBelow (⟨V, hV⟩ : Code n dim K g) d := Iff.rfl

theorem nativeActualDistance_iff_legacy
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (hV : V.conjTranspose * V = 1) (d : ℕ) :
    NativeActualDistance V d ↔ HasActualDistance (⟨V, hV⟩ : Code n dim K g) d := Iff.rfl

theorem nativeStabilizer_iff_legacy {k : ℕ}
    (V : Matrix (PhysicalBasis n (fun _ => 2)) (Fin (2 ^ k) × Fin 1) ℂ)
    (hV : V.conjTranspose * V = 1) :
    NativeStabilizer V ↔ IsStabilizer (⟨V, hV⟩ : Code n (fun _ => 2) (2 ^ k) 1) := Iff.rfl

theorem nativeLogicalImage_eq_oldPU_preimage
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (hV : V.conjTranspose * V = 1) (q h : ℕ) :
    nativeLogicalImage V q h =
      puHomeomorphOld (Fin K) ⁻¹'
        ReviewIntegration.logicalImagePU (⟨V, hV⟩ : Code n dim K g) q h := by
  rw [nativeLogicalImage_eq_preimage V hV q h]
  rfl

theorem nativeLogicalImage_finite_iff_legacy
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (hV : V.conjTranspose * V = 1) (q h : ℕ) :
    (nativeLogicalImage V q h).Finite ↔
      (arbitraryLogicalImageAtMost (⟨V, hV⟩ : Code n dim K g) q h).Finite := by
  rw [nativeLogicalImage_eq_oldPU_preimage V hV q h]
  constructor
  · intro hf
    apply (ReviewIntegration.logicalImage_finite_iff
      (⟨V, hV⟩ : Code n dim K g) q h).mp
    have himage := hf.image (puHomeomorphOld (Fin K))
    simpa only [Set.image_preimage_eq _ (puHomeomorphOld (Fin K)).surjective] using himage
  · intro hf
    exact Set.Finite.preimage (puHomeomorphOld (Fin K)).injective.injOn
      ((ReviewIntegration.logicalImage_finite_iff
        (⟨V, hV⟩ : Code n dim K g) q h).mpr hf)

def nativeCriticalDepth
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ) (q : ℕ) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, 1 ≤ h ∧ r = (h : ℕ∞) ∧ (nativeLogicalImage V q h).Infinite}

theorem nativeCriticalDepth_eq_legacy
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ)
    (hV : V.conjTranspose * V = 1) (q : ℕ) :
    nativeCriticalDepth V q =
      hInfinityPositiveAtMost (⟨V, hV⟩ : Code n dim K g) q := by
  unfold nativeCriticalDepth hInfinityPositiveAtMost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨h, hp, hr, hi⟩
    exact ⟨h, hp, hr, (not_congr (nativeLogicalImage_finite_iff_legacy V hV q h)).mp hi⟩
  · rintro ⟨h, hp, hr, hi⟩
    exact ⟨h, hp, hr, (not_congr (nativeLogicalImage_finite_iff_legacy V hV q h)).mpr hi⟩

def NativeTheoremOne : Prop :=
  ∀ (n K g d : ℕ) (dim : Fin n → ℕ), 1 ≤ n → 2 ≤ K → 1 ≤ g → 2 ≤ d →
    ∀ V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ,
      V.conjTranspose * V = 1 → NativeDetectsBelow V d →
        ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → h < Arithmetic.criticalDepth q d →
          (nativeLogicalImage V q h).Finite ∧ ¬ Dense (nativeLogicalImage V q h)

theorem nativeTheoremOne_proved : NativeTheoremOne := by
  intro n K g d dim hn hK hg hd V hV hdetect q h hq hp hb
  obtain ⟨hf, hnd⟩ := theoremOnePositive_proved n K g d dim hn hK hg hd
    (⟨V, hV⟩ : Code n dim K g) hdetect q h hq hp hb
  refine ⟨(nativeLogicalImage_finite_iff_legacy V hV q h).mpr hf, ?_⟩
  rw [nativeLogicalImage_eq_oldPU_preimage V hV q h]
  exact not_congr (puHomeomorphOld (Fin K)).isOpenQuotientMap.dense_preimage_iff |>.mpr hnd

end CriticalDepth.ReviewV2

end
end Merged_NativeFiniteMain

/- StabilizerCircle -/
section Merged_StabilizerCircle
/-!
# The closed-circle conclusion under the original stabilizer-code assumptions

The logical involution is derived from the actual-distance and stabilizer
hypotheses. It is not supplied as an extra witness. The ambient projective
unitary space and subgroup structures are the native Mathlib objects.
-/

noncomputable section

namespace CriticalDepth.ReviewV2

open Manuscript

/-- The actual stabilizer construction contains a nontrivial closed circle
subgroup at the critical common depth budget. -/
theorem stabilizer_critical_closed_circle
    (n k d q : ℕ) (_hk : 1 ≤ k) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (C : Code n (fun _ => 2) (2 ^ k) 1)
    (hstabilizer : IsStabilizer C) (hdistance : HasActualDistance C d) :
    ∃ S : Subgroup (PU (Fin (2 ^ k))),
      IsClosed (S : Set (PU (Fin (2 ^ k)))) ∧ S ≠ ⊥ ∧
      Nonempty (Circle ≃ₜ* S) ∧
      (S : Set (PU (Fin (2 ^ k)))) ⊆
        puToProjectiveOperator (Fin (2 ^ k)) ⁻¹'
          arbitraryLogicalImageAtMost C q (Arithmetic.criticalDepth q d) := by
  classical
  obtain ⟨p, W, hcard, hencoded, hself, hsq, hnonscalar⟩ :=
    stabilizer_exact_logicalPauli C hstabilizer hdistance
  refine ⟨circleRotationSubgroup W hself hsq,
    isClosed_circleRotationSubgroup hself hsq hnonscalar,
    circleRotationSubgroup_ne_bot hself hsq hnonscalar,
    ⟨circleRotationEquiv hself hsq hnonscalar⟩, ?_⟩
  apply circleRotationSubgroup_subset_of_rotation_mem W hself hsq
  intro t
  change puToProjectiveOperator (Fin (2 ^ k))
    (projectiveMk (ι := Fin (2 ^ k)) (unitaryRotation W hself hsq t)) ∈
      arbitraryLogicalImageAtMost C q (Arithmetic.criticalDepth q d)
  rw [puToProjectiveOperator_mk]
  have hpdist : 2 ≤ (pauliSupport p).card := by simpa only [hcard] using hd
  have hsynthesis := pauli_rotation_synthesis q hq p hpdist t
  rw [hcard] at hsynthesis
  obtain ⟨c, hceval⟩ := hsynthesis
  apply logicalImage_subset_atMost C q (Arithmetic.criticalDepth q d)
    (Arithmetic.criticalDepth q d) (le_refl _)
  refine ⟨c, rotation W t, ?_, rfl⟩
  rw [hceval]
  exact implements_rotation_subspace C _ W hencoded hself hsq t

/-- The same genuine logical Pauli has the exponential formula and exact
projective kernel; no additional generator hypothesis is assumed. -/
theorem stabilizer_logical_rotation_exp_and_kernel
    {n k d : ℕ} (C : Code n (fun _ => 2) (2 ^ k) 1)
    (hstabilizer : IsStabilizer C) (hdistance : HasActualDistance C d) :
    ∃ (W : Operator (Fin (2 ^ k))) (hself : star W = W) (hsq : W * W = 1),
      ¬ IsScalar W ∧ ∀ t : ℝ,
        NormedSpace.exp ((Complex.I * (t : ℂ)) • W) = rotation W t ∧
        (projectiveRotation W hself hsq t = 1 ↔
          ∃ j : ℤ, t = (j : ℝ) * Real.pi) := by
  obtain ⟨_p, W, _hcard, _hencoded, hself, hsq, hnonscalar⟩ :=
    stabilizer_exact_logicalPauli C hstabilizer hdistance
  exact ⟨W, hself, hsq, hnonscalar, fun t =>
    ⟨exp_involution_eq_rotation hsq t,
      projectiveRotation_eq_one_iff hself hsq hnonscalar t⟩⟩

namespace Examples

/-- A closed original-hypothesis application using the explicit [[4,2,2]] code. -/
theorem fourQubit_closed_circle_at_budget_one :
    ∃ S : Subgroup (PU (Fin (2 ^ 2))),
      IsClosed (S : Set (PU (Fin (2 ^ 2)))) ∧ S ≠ ⊥ ∧
      Nonempty (Circle ≃ₜ* S) ∧
      (S : Set (PU (Fin (2 ^ 2)))) ⊆
        puToProjectiveOperator (Fin (2 ^ 2)) ⁻¹'
          arbitraryLogicalImageAtMost FourQubit.code 2 1 := by
  simpa only [MainExamples.fourQubit_binary_criticalDepth] using
    stabilizer_critical_closed_circle 4 2 2 2 (by decide) (by decide) (by decide)
      FourQubit.code FourQubit.isStabilizer FourQubit.hasActualDistance_two

end Examples

end CriticalDepth.ReviewV2

end
end Merged_StabilizerCircle

/- NativeMainStatements -/
section Merged_NativeMainStatements
noncomputable section

namespace CriticalDepth.ReviewV2

open Matrix Manuscript

def NativeTheoremTwo : Prop :=
  ∀ (n k d q : ℕ), 1 ≤ k → 2 ≤ d → 2 ≤ q →
    ∀ V : Matrix (PhysicalBasis n (fun _ => 2)) (Fin (2 ^ k) × Fin 1) ℂ,
      V.conjTranspose * V = 1 → NativeStabilizer V → NativeActualDistance V d →
        nativeCriticalDepth V q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
          ∃ S : Subgroup (PU (Fin (2 ^ k))),
            IsClosed (S : Set (PU (Fin (2 ^ k)))) ∧ S ≠ ⊥ ∧
              Nonempty (Circle ≃ₜ* S) ∧
                (S : Set (PU (Fin (2 ^ k)))) ⊆
                  nativeLogicalImage V q (Arithmetic.criticalDepth q d)

theorem nativeTheoremTwo_proved : NativeTheoremTwo := by
  intro n k d q hk hd hq V hV hs hdist
  let C : Code n (fun _ => 2) (2 ^ k) 1 := ⟨V, hV⟩
  obtain ⟨hc, _⟩ := theoremTwoPositive_proved n k d q hk hd hq C hs hdist
  refine ⟨(nativeCriticalDepth_eq_legacy V hV q).trans hc, ?_⟩
  obtain ⟨S, hclosed, hnontrivial, hequiv, hsubset⟩ :=
    stabilizer_critical_closed_circle n k d q hk hd hq C hs hdist
  refine ⟨S, hclosed, hnontrivial, hequiv, ?_⟩
  simpa only [nativeLogicalImage_eq_preimage V hV q
    (Arithmetic.criticalDepth q d)] using hsubset

end CriticalDepth.ReviewV2

end
end Merged_NativeMainStatements

/- CriticalCircleWitness -/
section Merged_CriticalCircleWitness
/-!
# One critical-depth witness for the exponential, exact kernel, and closed circle

The input is a raw complex encoding matrix with its isometry, stabilizer, and
actual-distance hypotheses. The legacy code structure is used only inside the
proof to reuse the accepted Pauli witness and synthesis theorems. The same
logical matrix W appears in every conclusion, including the exact range of S.
-/

noncomputable section

namespace CriticalDepth.ReviewV2

open Matrix Manuscript

/-- The original hypotheses supply one logical generator with all the stated
analytic, algebraic, topological, and circuit-budget properties together. -/
theorem critical_circle_joint_witness
    (n k d q : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (V : Matrix (PhysicalBasis n (fun _ => 2)) (Fin (2 ^ k) × Fin 1) ℂ)
    (hV : V.conjTranspose * V = 1)
    (hstabilizer : NativeStabilizer V) (hdistance : NativeActualDistance V d) :
    nativeCriticalDepth V q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
    ∃ (W : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
      (hself : star W = W) (hsq : W * W = 1)
      (S : Subgroup (PU (Fin (2 ^ k)))),
      ¬ IsScalar W ∧
      (∀ t : ℝ, NormedSpace.exp ((Complex.I * (t : ℂ)) • W) = rotation W t) ∧
      (∀ t : ℝ, projectiveRotation W hself hsq t = 1 ↔
        ∃ j : ℤ, t = (j : ℝ) * Real.pi) ∧
      (∀ t : ℝ, projectiveRotation W hself hsq t ∈
        nativeLogicalImage V q (Arithmetic.criticalDepth q d)) ∧
      IsClosed (S : Set (PU (Fin (2 ^ k)))) ∧ S ≠ ⊥ ∧
      Nonempty (Circle ≃ₜ* S) ∧
      (∀ x : PU (Fin (2 ^ k)), x ∈ S ↔
        ∃ t : ℝ, projectiveRotation W hself hsq t = x) := by
  classical
  let C : Code n (fun _ => 2) (2 ^ k) 1 := ⟨V, hV⟩
  have hlegacyStabilizer : IsStabilizer C :=
    (nativeStabilizer_iff_legacy V hV).mp hstabilizer
  have hlegacyDistance : HasActualDistance C d :=
    (nativeActualDistance_iff_legacy V hV d).mp hdistance
  have hcritical : nativeCriticalDepth V q = (Arithmetic.criticalDepth q d : ℕ∞) :=
    (nativeCriticalDepth_eq_legacy V hV q).trans
      (theoremTwoPositive_proved n k d q hk hd hq C hlegacyStabilizer hlegacyDistance).1
  refine ⟨hcritical, ?_⟩
  obtain ⟨p, W, hcard, hencoded, hself, hsq, hnonscalar⟩ :=
    stabilizer_exact_logicalPauli C hlegacyStabilizer hlegacyDistance
  have hmembership : ∀ t : ℝ, projectiveRotation W hself hsq t ∈
      nativeLogicalImage V q (Arithmetic.criticalDepth q d) := by
    intro t
    rw [nativeLogicalImage_eq_preimage V hV q (Arithmetic.criticalDepth q d)]
    change puToProjectiveOperator (Fin (2 ^ k))
      (projectiveMk (ι := Fin (2 ^ k)) (unitaryRotation W hself hsq t)) ∈
        arbitraryLogicalImageAtMost C q (Arithmetic.criticalDepth q d)
    rw [puToProjectiveOperator_mk]
    have hpdist : 2 ≤ (pauliSupport p).card := by simpa only [hcard] using hd
    have hsynthesis := pauli_rotation_synthesis q hq p hpdist t
    rw [hcard] at hsynthesis
    obtain ⟨c, hceval⟩ := hsynthesis
    apply logicalImage_subset_atMost C q (Arithmetic.criticalDepth q d)
      (Arithmetic.criticalDepth q d) (le_refl _)
    refine ⟨c, rotation W t, ?_, rfl⟩
    rw [hceval]
    exact implements_rotation_subspace C _ W hencoded hself hsq t
  refine ⟨W, hself, hsq, circleRotationSubgroup W hself hsq, hnonscalar,
    exp_involution_eq_rotation hsq,
    projectiveRotation_eq_one_iff hself hsq hnonscalar,
    hmembership, isClosed_circleRotationSubgroup hself hsq hnonscalar,
    circleRotationSubgroup_ne_bot hself hsq hnonscalar,
    ⟨circleRotationEquiv hself hsq hnonscalar⟩, ?_⟩
  exact mem_circleRotationSubgroup_iff W hself hsq

end CriticalDepth.ReviewV2

end
end Merged_CriticalCircleWitness
