module

public import Depth.SquareShor
public import Depth.LinearFault
public import Depth.BareOnset
public import Depth.ExactGeneration
public import Depth.FaultWindow
public import Depth.Manuscript20261114Baseline
public import Depth.FaultFirstBadOrder
public import Depth.UniformCSS
public import Depth.ShorLowerSaturation
public import Depth.Q37ConcreteThreshold
public import Depth.BaconShorProposition
public import Depth.StabilizerNativeGivens

public import Depth.SquareFull
public import Depth.NewCSSRate
public import Depth.AppJFull
public import Depth.OnsetGrowth

@[expose] public section
noncomputable section

open scoped BigOperators Kronecker ENat

namespace CircuitDepth

open CriticalDepth CriticalDepth.Arithmetic CriticalDepth.Manuscript CriticalDepth.ReviewV2
open CriticalDepth.FaultCircuitSupport CriticalDepth.FaultNativeModel
open CriticalDepth.FaultDepthArithmetic CriticalDepth.IndependentFaultHistories
open CriticalDepth.FaultFirstBadOrder

open CriticalDepth.FaultHistoryGeometry CriticalDepth.EncodedFaultRecovery Asymptotics
open scoped Topology

/- The interface names below have the same definitions in the challenge and
the solution. The proof library uses separate namespaces for these maps. -/

def tensorEntries {I : Type*} [Fintype I] {R : Type*} [CommMonoid R]
    {α β : I → Type*} (A : ∀ i, Matrix (α i) (β i) R) :
    Matrix ((i : I) → α i) ((i : I) → β i) R :=
  fun x y => ∏ i, A i (x i) (y i)

variable {n k K g q h d : ℕ} {dim : Fin n → ℕ}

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

def nativeCriticalDepth
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ) (q : ℕ) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, 1 ≤ h ∧ r = (h : ℕ∞) ∧ (nativeLogicalImage V q h).Infinite}

/-- The subgroup of finite words in classes with native circuit depth at most h. -/
def generatedLogicalSubgroup
    (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ) (q h : ℕ) :
    Subgroup (PU (Fin K)) :=
  Subgroup.closure (nativeLogicalImage V q h)

def nativeDenseDepth (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ) (q : ℕ) : ℕ∞ :=
  positiveDepthInf (fun h => (generatedLogicalSubgroup V q h).topologicalClosure = ⊤)

def nativeExactDepth (V : Matrix (PhysicalBasis n dim) (Fin K × Fin g) ℂ) (q : ℕ) : ℕ∞ :=
  positiveDepthInf (fun h => generatedLogicalSubgroup V q h = ⊤)

def BareLogical (V : Matrix (QubitBasis n) (Fin K × Fin g) ℂ) (G : PauliGroupOn n)
    (p : Fin n → SinglePauli) : Prop :=
  (∀ U ∈ G, U.val * pauliMatrix 0 p = pauliMatrix 0 p * U.val) ∧
  ¬ ∃ c : ℂ, pauliMatrix 0 p * V = c • V

def BareMinimum (V : Matrix (QubitBasis n) (Fin K × Fin g) ℂ) (G : PauliGroupOn n)
    (d : ℕ) : Prop :=
  (∀ p, BareLogical V G p → d ≤ (pauliSupport p).card) ∧
  ∃ p, BareLogical V G p ∧ (pauliSupport p).card = d

def PassesPaulis (V : Matrix (QubitBasis n) (Fin K × Fin 1) ℂ) (L : QLayers n q h) : Prop :=
  ∀ (a : List (Fin h)) (i : Fin h) (b : List (Fin h)), List.finRange h = a ++ i :: b →
    ∀ (j : Fin n) (p : Fin n → SinglePauli), (pauliSupport p).Nonempty →
      pauliSupport p ⊆ (L i).support j →
      IsScalar (V.conjTranspose * propagate (layerSequenceEval (b.map L)) (pauliMatrix 0 p) * V)

def pauliSafeImage (V : Matrix (QubitBasis n) (Fin K × Fin 1) ℂ) (q h : ℕ) :
    Set (PU (Fin K)) :=
  {x | ∃ r : ℕ, r ≤ h ∧ ∃ L : QLayers n q r, PassesPaulis V L ∧
     ∃ W : Matrix.unitaryGroup (Fin K) ℂ, ∃ Z : Matrix.unitaryGroup (Fin 1) ℂ,
       circuitEval L * V = V * (W.val ⊗ₖ Z.val) ∧ projectiveMk (Fin K) W = x}

def physicalFault {L : Layers n q} (i : Location L) (p : FaultLabel i) :
    Operator (QubitBasis n) :=
  pauliMatrix 0 (extendLocalPauli (supportAt L i.val) p.val)

def encodedBranch (C : Code n (fun _ => 2) K 1) {L : Layers n q}
    (x : History (fun i : Location L => FaultLabel i)) :
    Matrix (QubitBasis n) (Fin K × Fin 1) ℂ :=
  outputHistory (insertion L) physicalFault x (chronologicalFaults x) * C.encoding

def circuitInfidelity (C : Code n (fun _ => 2) K 1) (L : Layers n q)
    (μ : Law (fun i : Location L => FaultLabel i)) : ℝ → ℝ :=
  optimalInfidelity μ (encodedBranch C)

def perCodeExponent (C : Code n (fun _ => 2) K 1) (q h : ℕ) : ℕ∞ :=
  FaultExponent.worstCaseExponent fun e : Experiment C q h =>
    circuitInfidelity C e.layers e.law

/-- Appendix A. Joint evaluation on a finite type complex algebra. -/
theorem finite_evaluation {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] {ι : Type*} [Fintype ι] (r : ι → R)
    (h : ∀ i, ∀ p ∈ (⊥ : Ideal R).minimalPrimes,
      ∀ D : Derivation ℂ (FractionRing (R ⧸ p)) (FractionRing (R ⧸ p)),
        D (quotientFractionMap ℂ R p (r i)) = 0) :
    (Set.range fun f : R →ₐ[ℂ] ℂ => fun i => f (r i)).Finite ∧
    (Set.range fun f : R →ₐ[ℂ] ℂ => fun i => f (r i)).encard ≤
      ((⊥ : Ideal R).minimalPrimes).encard := by
  exact ⟨Manuscript20261114.finiteEvaluationImage r h,
    Manuscript20261114.evaluationImage_encard_le_minimalPrimes r h⟩

/-- Theorem 1. Detection on all sets of size below d suffices. -/
theorem finite_below_distance (C : Code n dim K g)
    (hn : 1 ≤ n) (hK : 2 ≤ K) (hg : 1 ≤ g) (hd : 2 ≤ d)
    (hD : DetectsBelow C d) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hb : h < criticalDepth q d) :
    (nativeLogicalImage C.encoding q h).Finite ∧ ¬ Dense (nativeLogicalImage C.encoding q h) := by
  exact nativeTheoremOne_proved n K g d dim hn hK hg hd C.encoding C.isometry hD q h hq hh hb

/-- Theorem 1, bare distance. No hypothesis on dressed distance is needed. -/
theorem finite_below_bare (C : Code n (fun _ => 2) K g) (G : PauliGroupOn n)
    (hK : 2 ≤ K) (hg : 1 ≤ g) (hq : 2 ≤ q) (hG : GaugeSystem C.encoding G)
    (hm : ∀ p, BareLogical C.encoding G p → d ≤ (pauliSupport p).card)
    (hb : h < criticalDepth q d) : (nativeLogicalImage C.encoding q h).Finite := by
  exact bare_finite C hK hg hq hG hm h hb

/-- Theorem 2(1). A closed circle occurs at the first infinite depth. -/
theorem bare_threshold (C : Code n (fun _ => 2) K g) (G : PauliGroupOn n)
    (hn : 1 ≤ n) (hK : 2 ≤ K) (hg : 1 ≤ g) (hq : 2 ≤ q)
    (hd : 2 ≤ d) (hG : GaugeSystem C.encoding G) (hm : BareMinimum C.encoding G d) :
    nativeCriticalDepth C.encoding q = (criticalDepth q d : ℕ∞) ∧
      ∃ S : Subgroup (PU (Fin K)), IsClosed (S : Set (PU (Fin K))) ∧ S ≠ ⊥ ∧
        Nonempty (Circle ≃ₜ* S) ∧ (S : Set (PU (Fin K))) ⊆
          nativeLogicalImage C.encoding q (criticalDepth q d) := by
  exact bare_onset C hn hK hg hq hd hG hm

/-- Theorem 2(1) for stabilizer subspaces using ordinary distance. -/
theorem subspace_threshold (C : Code n (fun _ => 2) (2^k) 1)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hq : 2 ≤ q) (hs : IsStabilizer C)
    (hD : HasActualDistance C d) :
    nativeCriticalDepth C.encoding q = (criticalDepth q d : ℕ∞) ∧
      ∃ S : Subgroup (PU (Fin (2^k))), IsClosed (S : Set (PU (Fin (2^k)))) ∧ S ≠ ⊥ ∧
        Nonempty (Circle ≃ₜ* S) ∧ (S : Set (PU (Fin (2^k)))) ⊆
          nativeLogicalImage C.encoding q (criticalDepth q d) := by
  exact nativeTheoremTwo_proved n k d q hk hd hq C.encoding C.isometry hs hD

/-- Theorem 2(2). Exact generation allows words of arbitrary finite length. -/
theorem exact_generation (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g) (q : ℕ) :
    nativeExactDepth C.encoding q = max (nativeCriticalDepth C.encoding q)
      (nativeDenseDepth C.encoding q) := by
  exact nativeExactDepth_eq_max C.encoding C.isometry hK hg q

/-- Proposition 1. At each depth the set is finite. Its union is countable. -/
theorem single_fault_finiteness (C : Code n (fun _ => 2) K 1) (hK : 2 ≤ K) (q : ℕ) :
    (∀ h : ℕ, (pauliSafeImage C.encoding q h).Finite) ∧
    (⋃ h : ℕ, pauliSafeImage C.encoding q h).Countable := by
  exact ⟨pauliSafe_finite C hK q, Set.countable_iUnion (fun h => (pauliSafe_finite C hK q h).countable)⟩

/-- Outside the detection set, every implementation has linear optimal loss. -/
theorem linear_infidelity (C : Code n (fun _ => 2) K 1)
    (hK : 2 ≤ K) (L : QLayers n q h) (H : ℕ) (hh : h ≤ H)
    (W : Matrix.unitaryGroup (Fin K) ℂ) (Z : Matrix.unitaryGroup (Fin 1) ℂ)
    (hw : circuitEval L * C.encoding = C.encoding * (W.val ⊗ₖ Z.val))
    (hout : projectiveMk (Fin K) W ∉ pauliSafeImage C.encoding q H)
    (μ : Law (fun i : Location ((List.finRange h).map L) => FaultLabel i)) :
    circuitInfidelity C ((List.finRange h).map L) μ =Θ[𝓝[>] (0 : ℝ)] fun p => p := by
  exact outside_detection_linear C hK L H hh W Z hw hout μ

/-- Appendix I. The position is one-based. The onset window has one layer. -/
theorem fault_window (C : Code n (fun _ => 2) K 1) (L : QLayers n q h)
    (hq : 2 ≤ q) (hD : DetectsBelow C d)
    (W : Operator (Fin K)) (hW : Implements C (circuitEval L) W)
    (a : List (Fin h)) (i : Fin h) (b : List (Fin h)) (hx : List.finRange h = a ++ i :: b)
    (j : Fin n) (P : Operator (QubitBasis n)) (hp : SupportedOn P ((L i).support j))
    (hb : ¬ IsScalar (C.encoding.conjTranspose *
      propagate (layerSequenceEval (b.map L)) P * C.encoding)) :
    Nat.clog q d ≤ a.length + 1 ∧ a.length + 1 ≤ h - Nat.clog q d + 1 ∧
      (h = 2 * Nat.clog q d - 1 → a.length + 1 = Nat.clog q d) := by
  exact single_fault_window C L hq hD W hW a i b hx j P hp hb

/-- Every realization outside the detection set has a violating Pauli in the window. -/
theorem witness_in_window (C : Code n (fun _ => 2) K 1)
    (L : QLayers n q h) (H : ℕ) (hh : h ≤ H) (hq : 2 ≤ q) (hD : DetectsBelow C d)
    (W : Matrix.unitaryGroup (Fin K) ℂ) (Z : Matrix.unitaryGroup (Fin 1) ℂ)
    (hw : circuitEval L * C.encoding = C.encoding * (W.val ⊗ₖ Z.val))
    (hout : projectiveMk (Fin K) W ∉ pauliSafeImage C.encoding q H) :
    ∃ (a : List (Fin h)) (i : Fin h) (b : List (Fin h)) (j : Fin n) (p : Fin n → SinglePauli),
      List.finRange h = a ++ i :: b ∧ (pauliSupport p).Nonempty ∧
      pauliSupport p ⊆ (L i).support j ∧
      ¬ IsScalar (C.encoding.conjTranspose *
        propagate (layerSequenceEval (b.map L)) (pauliMatrix 0 p) * C.encoding) ∧
      Nat.clog q d ≤ a.length + 1 ∧ a.length + 1 ≤ h - Nat.clog q d + 1 ∧
      (H = 2 * Nat.clog q d - 1 → a.length + 1 = Nat.clog q d) := by
  have hn : ¬ PassesPaulis C.encoding L := fun hp => hout ⟨h,hh,L,hp,W,Z,hw,rfl⟩
  unfold PassesPaulis at hn
  push Not at hn
  obtain ⟨a,i,b,hx,j,p,hne,hs,hbad⟩ := hn
  have hW : Implements C (circuitEval L) W.val := ⟨W.property,Z.val,Z.property,hw⟩
  obtain ⟨hl,hu,_⟩ := fault_window C L hq hD _ hW a i b hx j _
    ((pauliMatrix_supportedOn_pauliSupport p).mono hs) hbad
  have hlen := congrArg List.length hx
  simp only [List.length_finRange,List.length_append,List.length_cons] at hlen
  exact ⟨a,i,b,j,p,hx,hne,hs,hbad,hl,hu,by omega⟩

/-- Appendix C. The first failed joint Knill–Laflamme test gives the exact error order. -/
theorem first_failure (C : Code n (fun _ => 2) K 1) (hK : 2 ≤ K)
    (L : Layers n q) (μ : Law (fun i : Location L => FaultLabel i)) :
    FaultExponent.exponent (circuitInfidelity C L μ) =
      firstUncorrectableOrder (encodedBranch C (L := L)) := by
  let _ : NeZero K := ⟨by omega⟩
  exact (historyErrorExponents_eq_firstUncorrectableOrder μ (encodedBranch C)
    (encodedBranch_isometry C)).1

/-- Theorem 3. Worst-case entanglement infidelity with optimal terminal recovery. -/
theorem suppression_bounds (C : Code n (fun _ => 2) (2^k) 1) (hs : IsStabilizer C)
    (hD : HasActualDistance C d) (hd : 2 ≤ d) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    (lowerEnvelope q d h : ℕ∞) ≤ perCodeExponent C q h ∧
      perCodeExponent C q h ≤ (upperEnvelope q d h : ℕ∞) := by
  exact ⟨perCodeExponent_floor C q d h (by omega) hD.1,
    FaultNativeCeiling.perCodeExponent_ceiling C hs hD hd hq hh⟩

/-- Theorem 3. When the upper bound is one, every such code attains it. -/
theorem suppression_one (C : Code n (fun _ => 2) (2^k) 1) (hs : IsStabilizer C)
    (hD : HasActualDistance C d) (hd : 2 ≤ d) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hsmall : d ≤ 2 * q ^ ceilHalf h) : perCodeExponent C q h = 1 := by
  obtain ⟨hl,hu⟩ := suppression_bounds C hs hD hd hq hh
  apply le_antisymm
  · apply hu.trans
    change (upperEnvelope q d h : ℕ∞) ≤ ((1 : ℕ) : ℕ∞)
    apply ENat.natCast_le_natCast.mpr
    exact (ceilDiv_le_iff d _ 1 (by omega)).mpr (by simpa using hsmall)
  · apply le_trans _ hl
    change ((1 : ℕ) : ℕ∞) ≤ _
    exact ENat.natCast_le_natCast.mpr (ceilDiv_pos (by omega : 0 < d) _)

/-- Pointwise sharpness. The rectangular Shor witness can depend on q and h. -/
theorem rectangular_lower (d q h : ℕ) (hd : 2 ≤ d) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    ∃ C : Code (lowerEnvelope q d h * (q^h + q) * d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧
      perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) := by
  obtain ⟨C,hs,hD,he,_⟩ := FaultShorSaturation.exists_shor_lower_saturation d q h hd hq hh
  exact ⟨C,hs,hD,he⟩

/-- A single square Shor witness in the full-block and equal-bound cases. -/
theorem square_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : Code (d * d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧ ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
      (h = 1 ∨ lowerEnvelope q d h = upperEnvelope q d h ∨ (q^h + q) ∣ d) →
      perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) := by
  exact FaultShorSaturation.square_shor d hd

/-- A fixed high-rate witness for upper saturation and physical rigidity when q^h ≤ R. -/
theorem uniform_upper_rigidity (R : ℕ) (hR : 2 ^ 20 ≤ R) :
    ∃ (k : ℕ) (C : Code (R^12) (fun _ => 2) (2^k) 1),
      k = R^12 - R^4 - R^6 ∧ IsStabilizer C ∧ HasActualDistance C (R^2) ∧
      ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → q^h ≤ R →
        perCodeExponent C q h = (upperEnvelope q (R^2) h : ℕ∞) ∧
        ∀ (L : Layers (R^12) q), L.length ≤ h → ∀ W, Implements C (layerSequenceEval L) W →
          ∃ (x z : Fin (R^12) → SinglePauli) (a : ℂˣ), star (a : ℂ) * (a : ℂ) = 1 ∧
            layerSequenceEval L = (a : ℂ) • tensorEntries (fun i => (x i).matrix * (z i).matrix) := by
  exact Manuscript20261114.CSSCheckSpaces.uniform_css R hR

/-- Appendix G. Elongated Bacon–Shor codes separate continuous and dense control. -/
theorem elongated_thresholds (m b : ℕ) (hm : 1 ≤ m) (hmb : m ≤ b) (hq : 2 ≤ q)
    (hsize : (m+1)*q^(criticalDepth q (m+1)) < b+1) :
    ∃ C : Code ((m+1)*(b+1)) (fun _ => 2) 2 (2^(m*b)),
      HasActualDistance C (m+1) ∧
      nativeCriticalDepth C.encoding q = (criticalDepth q (m+1) : ℕ∞) ∧
      nativeCriticalDepth C.encoding q < nativeDenseDepth C.encoding q ∧
      nativeDenseDepth C.encoding q = nativeExactDepth C.encoding q := by
  open CriticalDepth.FaultShorSaturation.BaconShor in
    exact ⟨baconShorCode m b, baconShorCode_hasActualDistance hmb,
      baconShor_nativeCriticalDepth hm hmb q hq, baconShor_elongated_thresholds hm hmb q hq hsize⟩

/-- Appendix H. The 37-qubit construction separates density from exact generation. -/
theorem thirty_seven :
    ∃ C : Code 37 (fun _ => 2) 2 1, HasActualDistance C 7 ∧
      nativeDenseDepth C.encoding 3 = 1 ∧ nativeCriticalDepth C.encoding 3 = 3 ∧
      nativeExactDepth C.encoding 3 = 3 := by
  exact ⟨Q37BinaryData.q37CanonicalCode, Q37BinaryData.q37CanonicalCode_actualDistance,
    Q37BinaryData.q37CanonicalCode_thresholds⟩

/-- The encoding range is the joint fixed space of pure X and pure Z checks. -/
def IsCSSCode {n k : ℕ} (C : Code n (fun _ => 2) (2^k) 1) : Prop :=
  ∃ H J : Submodule (ZMod 2) (Fin n → ZMod 2),
    (∀ x ∈ H, ∀ z ∈ J, dotProduct x z = 0) ∧
    Set.range (fun v => C.encoding.mulVec v) =
      {v | (∀ x ∈ H, (pauliMatrix 0 (fun i => if x i = 0 then .I else .X)).mulVec v = v) ∧
        ∀ z ∈ J, (pauliMatrix 0 (fun i => if z i = 0 then .I else .Z)).mulVec v = v}

/-- Equality on every physical input, including vectors outside the code. -/
def PhysicalPauli {n K : ℕ} (C : Code n (fun _ => 2) K 1) (q h : ℕ) : Prop :=
  ∀ (L : Layers n q), L.length ≤ h → ∀ W, Implements C (layerSequenceEval L) W →
    ∃ (a : ℂ) (P : Fin n → SinglePauli), star a * a = 1 ∧
      layerSequenceEval L = a • pauliMatrix 0 P

/-- Theorem 3. A fixed square Shor code, including the depth-h identity witness. -/
theorem square_shor_simultaneous (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : Code (d*d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ x b, C.encoding x b =
        if ∀ i : Fin d, (∑ j : Fin d,
          if x (finProdFinEquiv (i,j)) = 0 then (0 : ZMod 2) else 1) =
          (if b.1 = 0 then 0 else 1) then a else 0) ∧
      ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
        perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) ∧
        ∃ L : Layers (d*d) q, L.length = h ∧ Implements C (layerSequenceEval L) 1 ∧
          ∀ μ : Law (fun i : Location L => FaultLabel i),
            circuitInfidelity C L μ =Θ[𝓝[>] (0 : ℝ)] fun p => p ^ lowerEnvelope q d h := by
  exact FaultShorSaturation.Square.square_shor_lower d hd

/-- Theorems 3 and 4. All eligible code lengths, with one witness for all arities and depths. -/
theorem css_rigidity_and_saturation :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ d : ℕ, 2 ≤ d → d * Nat.clog 2 d ≤ M →
      ∃ (k : ℕ) (C : Code (M^6) (fun _ => 2) (2^k) 1),
        k = M^6 - M^2 - M^4 ∧ IsCSSCode C ∧ IsStabilizer C ∧ HasActualDistance C d ∧
        (∀ q h : ℕ, 1 ≤ q → 2 * q ^ ceilHalf h < d → PhysicalPauli C q h) ∧
        ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  exact Manuscript20261114.CSSCheckSpaces.planted_family

/-- Theorem 3. Arbitrarily high rate at each fixed distance, including distance two. -/
theorem css_high_rate (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (n k : ℕ) (C : Code n (fun _ => 2) (2^k) 1),
      N < n ∧ 1 - ε < (k : ℝ) / (n : ℝ) ∧ IsCSSCode C ∧ IsStabilizer C ∧
      HasActualDistance C d ∧ ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
        perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  exact Manuscript20261114.CSSCheckSpaces.fixed_distance_rate d hd ε hε N

/-- Appendix J. The dressed and bare distances and a minimum-weight protected pair. -/
theorem gauge_separation (r M : ℕ) (hr : 2 ≤ r) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
      GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
      (∃ X Z : Fin (M*r*r) → SinglePauli,
        BareLogical C.encoding G X ∧ BareLogical C.encoding G Z ∧
        (pauliSupport X).card = M*r ∧ (pauliSupport Z).card = M*r ∧
        pauliMatrix 0 X * pauliMatrix 0 Z = -(pauliMatrix 0 Z * pauliMatrix 0 X)) ∧
      ∀ q : ℕ, 2 ≤ q → nativeCriticalDepth C.encoding q = (criticalDepth q (M*r) : ℕ∞) := by
  exact AppendixJ.separation_full r M hr hM hodd

/-- Appendix J. Increasing the gauge dimension at fixed dressed distance delays onset. -/
theorem gauge_delay (r q H : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ M : ℕ, 3 ≤ M ∧ Odd M ∧
      ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
        GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
        (H : ℕ∞) < nativeCriticalDepth C.encoding q ∧ nativeCriticalDepth C.encoding q < ⊤ := by
  exact CriticalDepth.gauge_unbounded r q H hr hq

/-- Appendix K. A nonstabilizer subspace code with prescribed onset and exact depth. -/
theorem delayed_control (r R q : ℕ) (hr : 2 ≤ r) (hrR : r < R) (hq : 2 ≤ q) :
    ∃ C : Code (1 + (R^2 + 1) * q^(criticalDepth q R - 1) + R^2) (fun _ => 2) 2 1,
      ¬ IsStabilizer (k := 1) C ∧ HasActualDistance C r ∧
      nativeCriticalDepth C.encoding q = (criticalDepth q R : ℕ∞) ∧
      nativeExactDepth C.encoding q = (criticalDepth q R : ℕ∞) := by
  exact Delayed.delayed_control r R q hr hrR hq

/-- Appendix K. At fixed distance the finite onset depth has no upper bound. -/
theorem delayed_unbounded (r q H : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ n : ℕ, ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧
      HasActualDistance C r ∧ (H : ℕ∞) < nativeCriticalDepth C.encoding q ∧
      nativeCriticalDepth C.encoding q = nativeExactDepth C.encoding q ∧
      nativeExactDepth C.encoding q < ⊤ := by
  exact Delayed.unbounded_onset r q H hr hq

/-- Appendix K. Taking R equal to two to the power r gives linear growth at fixed arity. -/
theorem delayed_linear (r q : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ n t : ℕ, ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧
      HasActualDistance C r ∧ nativeCriticalDepth C.encoding q = (t : ℕ∞) ∧
      nativeExactDepth C.encoding q = (t : ℕ∞) ∧ 2*r ≤ q * (t+1) ∧ t < 2*r := by
  exact Delayed.linear_onset r q hr hq

/-- Appendix K. Even an eventual affine upper bound in the logarithm fails. -/
theorem delayed_beyond_log (q A B N : ℕ) (hq : 2 ≤ q) :
    ∃ r n : ℕ, N < r ∧ 2 ≤ r ∧
      ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧ HasActualDistance C r ∧
        ((A * Nat.clog q r + B : ℕ) : ℕ∞) < nativeCriticalDepth C.encoding q ∧
        nativeCriticalDepth C.encoding q = nativeExactDepth C.encoding q ∧
        nativeExactDepth C.encoding q < ⊤ := by
  exact CriticalDepth.beyond_logarithmic q A B N hq

end CircuitDepth
