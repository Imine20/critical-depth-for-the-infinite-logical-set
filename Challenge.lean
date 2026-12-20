module
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Circuit depth, logical control, and fault tolerance

This statement module uses only Mathlib. The comparison targets are in
namespace CircuitDepth. The solution supplies the definitions independently.
-/


@[expose] public section
noncomputable section

open scoped BigOperators Kronecker ENat


namespace CriticalDepth.Arithmetic

def ceilHalf (h : ℕ) : ℕ := (h + 1) / 2

def criticalDepth (q d : ℕ) : ℕ := 2 * Nat.clog q d - 1

def ceilDiv (w q : ℕ) : ℕ := if w = 0 then 0 else (w - 1) / q + 1

end CriticalDepth.Arithmetic

section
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

end CriticalDepth
end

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

end CriticalDepth

namespace CriticalDepth.Manuscript

open Matrix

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

def extendLocalPauli {n : ℕ} (S : Finset (Fin n)) (p : S → SinglePauli) :
    Fin n → SinglePauli :=
  fun i => if hi : i ∈ S then p ⟨i, hi⟩ else .I

variable {n : ℕ} {dim : Fin n → ℕ}

/-- Evaluation in physical execution order: the first listed layer acts first. -/
def layerSequenceEval {q : ℕ} : List (Layer n dim q) → Operator (PhysicalBasis n dim)
  | [] => 1
  | L :: layers => layerSequenceEval layers * L.eval

def pauliSupport (p : Fin n → SinglePauli) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≠ .I

variable {n K g d : ℕ}

abbrev PauliGroupOn (n : ℕ) := Subgroup (Matrix.unitaryGroup (QubitBasis n) ℂ)

def GaugeSystem (V : Matrix (QubitBasis n) (Fin K × Fin g) ℂ) (G : PauliGroupOn n) : Prop :=
  (∃ S : PauliGroupOn n, S ≤ G ∧ Set.range (fun v => V.mulVec v) =
    {v | ∀ U ∈ S, U.val.mulVec v = v}) ∧
  (∀ U ∈ G, IsPauli U.val ∧ ∃ Z : Matrix.unitaryGroup (Fin g) ℂ,
    U.val * V = V * ((1 : Operator (Fin K)) ⊗ₖ Z.val)) ∧
  Submodule.span ℂ {Z : Operator (Fin g) | ∃ U ∈ G,
    U.val * V = V * ((1 : Operator (Fin K)) ⊗ₖ Z)} = ⊤

end CriticalDepth.Manuscript

section
namespace CriticalDepth.ReviewV2

universe u

variable (ι : Type u) [Fintype ι] [DecidableEq ι]

-- Use the scalar star-algebra map with the standard complex field instances.
attribute [-instance] instCommCStarAlgebraComplex in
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

end CriticalDepth.ReviewV2
end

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

def positiveDepthInf (P : ℕ → Prop) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, 1 ≤ h ∧ r = (h : ℕ∞) ∧ P h}

end CriticalDepth.ReviewV2

namespace CriticalDepth.FaultCircuitSupport

open CriticalDepth.Manuscript

variable {n q K g : ℕ} {dim : Fin n → ℕ}

abbrev PhysicalOperator (n : ℕ) (dim : Fin n → ℕ) :=
  Operator (PhysicalBasis n dim)

def propagate (U A : PhysicalOperator n dim) : PhysicalOperator n dim :=
  U * A * U.conjTranspose

end CriticalDepth.FaultCircuitSupport

namespace CriticalDepth.Manuscript

open Matrix ReviewV2 FaultCircuitSupport

abbrev QLayers (n q h : ℕ) := Circuit n (fun _ => 2) q h

end CriticalDepth.Manuscript

namespace CriticalDepth.FaultDepthArithmetic

open CriticalDepth.Arithmetic
open scoped BigOperators

def lowerEnvelope (q d h : ℕ) : ℕ := ceilDiv d (q ^ h + q)

def upperEnvelope (q d h : ℕ) : ℕ := ceilDiv d (2 * q ^ ceilHalf h)

end CriticalDepth.FaultDepthArithmetic

namespace CriticalDepth.IndependentFaultHistories

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
variable {Label : Loc → Type*} [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]

abbrev History (Label : Loc → Type*) := ∀ i, Option (Label i)

/-- Nonempty native locations have a positive distribution on the
nonidentity fault labels. Clean behavior is the extra option. -/
structure Law (Label : Loc → Type*) [∀ i, Fintype (Label i)] where
  weight : ∀ i, Label i → ℝ
  positive : ∀ i a, 0 < weight i a
  normalized : ∀ i, ∑ a, weight i a = 1

def faults (x : History Label) : Finset Loc :=
  Finset.univ.filter fun i => x i ≠ none

def localMass (μ : Law Label) (p : ℝ) (i : Loc) : Option (Label i) → ℝ
  | none => 1 - p
  | some a => μ.weight i a * p

def mass (μ : Law Label) (p : ℝ) (x : History Label) : ℝ :=
  ∏ i, localMass μ p i (x i)

end CriticalDepth.IndependentFaultHistories

namespace CriticalDepth.Manuscript20261114

/-- Expected loss for a finite collection of fault histories. -/
noncomputable def expectedHistoryLoss {H : Type*} (histories : Finset H)
    (probability loss : H → ℝ) : ℝ :=
  ∑ x ∈ histories, probability x * loss x

end CriticalDepth.Manuscript20261114

namespace CriticalDepth.FaultEntanglementFidelity

open Matrix
open scoped BigOperators ComplexOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def logicalDim (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

/-- Entanglement fidelity with the maximally mixed logical input. -/
def fidelity (K : κ → Matrix ι ι ℂ) : ℝ :=
  (∑ j, Complex.normSq (K j).trace) / (logicalDim ι)^2

def loss (K : κ → Matrix ι ι ℂ) : ℝ := 1 - fidelity K

end CriticalDepth.FaultEntanglementFidelity

namespace CriticalDepth.FaultExponent

open CriticalDepth.IndependentFaultHistories CriticalDepth.Manuscript20261114

open Filter Set Asymptotics
open scoped BigOperators Topology ENat

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
variable {Label : Loc → Type*} [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]
variable {Recovery : Type*} [Nonempty Recovery]

/-- Every candidate applies one recovery to all histories. -/
def lossAt (μ : Law Label) (loss : History Label → Recovery → ℝ)
    (p : ℝ) (r : Recovery) : ℝ :=
  expectedHistoryLoss Finset.univ (mass μ p) (fun x => loss x r)

def optimalLoss (μ : Law Label) (loss : History Label → Recovery → ℝ) (p : ℝ) : ℝ :=
  sInf (Set.range (lossAt μ loss p))

/-- The supremum of the integer orders with a right-hand big-O bound. -/
def exponent (ε : ℝ → ℝ) : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧
    ε =O[𝓝[>] 0] fun p => p ^ m}

def worstCaseExponent {Circuit : Type*} (ε : Circuit → ℝ → ℝ) : ℕ∞ :=
  ⨅ c, exponent (ε c)

end CriticalDepth.FaultExponent

namespace CriticalDepth.EncodedFaultRecovery

open Matrix Set
open scoped BigOperators ENat
open CriticalDepth.FaultEntanglementFidelity
open CriticalDepth.IndependentFaultHistories

variable {Phys Log Loc : Type*}
variable [Fintype Phys] [DecidableEq Phys] [Fintype Log] [DecidableEq Log] [Nonempty Log]
variable [Fintype Loc] [DecidableEq Loc]
variable {Label : Loc → Type*} [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]

/-- A finite Kraus family defines a completely positive trace-preserving
terminal map from the physical register to the logical register. -/
structure TerminalRecovery (Phys Log : Type*) [Fintype Phys] [DecidableEq Phys]
    [Fintype Log] where
  count : ℕ
  kraus : Fin count → Matrix Log Phys ℂ
  complete : ∑ k, (kraus k).conjTranspose * kraus k = 1

def branchLoss (A : Matrix Phys Log ℂ) (R : TerminalRecovery Phys Log) : ℝ :=
  loss fun k => R.kraus k * A

def optimalInfidelity (μ : Law Label) (A : History Label → Matrix Phys Log ℂ) : ℝ → ℝ :=
  FaultExponent.optimalLoss μ (fun x => branchLoss (A x))

end CriticalDepth.EncodedFaultRecovery

namespace CriticalDepth.FaultHistoryGeometry

open CriticalDepth.Manuscript CriticalDepth.FaultCircuitSupport
open CriticalDepth.IndependentFaultHistories CriticalDepth.EncodedFaultRecovery
open CriticalDepth.FaultDepthArithmetic
open scoped Kronecker BigOperators ENat

variable {n q K : ℕ} {dim : Fin n → ℕ}

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
variable {Label : Loc → Type*} [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]

/-- One location is represented by its actual layer and gate slot,
with an exact split of the ideal circuit on both sides of that layer. -/
structure Insertion (layers : List (Layer n dim q)) where
  before : List (Layer n dim q)
  layer : Layer n dim q
  after : List (Layer n dim q)
  split : layers = before ++ layer :: after
  slot : Fin n

variable {layers : List (Layer n dim q)}

def outputFault (loc : Loc → Insertion layers)
    (P : ∀ i, Label i → PhysicalOperator n dim) (x : History Label) (i : Loc) :
    PhysicalOperator n dim :=
  (x i).elim 1 (fun a => propagate (layerSequenceEval (loc i).after) (P i a))

/-- The listed faulty locations are supplied in the circuit's reverse
execution order. Clean slots contribute the identity and may be omitted. -/
def outputHistory (loc : Loc → Insertion layers)
    (P : ∀ i, Label i → PhysicalOperator n dim) (x : History Label)
    (order : List Loc) : PhysicalOperator n dim :=
  (order.map (outputFault loc P x)).prod

end CriticalDepth.FaultHistoryGeometry

namespace CriticalDepth.FaultNativeModel

open CriticalDepth.EncodedFaultRecovery

open CriticalDepth.Arithmetic CriticalDepth.Manuscript CriticalDepth.FaultCircuitSupport
open CriticalDepth.FaultHistoryGeometry CriticalDepth.IndependentFaultHistories

open CriticalDepth.FaultDepthArithmetic
open scoped Kronecker ENat BigOperators

variable {n q K : ℕ}

abbrev Layers (n q : ℕ) := List (Layer n (fun _ => 2) q)

def supportAt (L : Layers n q) (i : Fin L.length × Fin n) : Finset (Fin n) :=
  (L.get i.1).support i.2

abbrev Location (L : Layers n q) :=
  {i : Fin L.length × Fin n // (supportAt L i).Nonempty}

abbrev FaultLabel {L : Layers n q} (i : Location L) :=
  {p : supportAt L i.val → SinglePauli // p ≠ fun _ => .I}

def insertion (L : Layers n q) (i : Location L) : Insertion L where
  before := L.take i.val.1.val
  layer := L.get i.val.1
  after := L.drop (i.val.1.val + 1)
  split := by
    have hd := List.drop_eq_getElem_cons i.val.1.isLt
    conv_lhs => rw [← List.take_append_drop i.val.1.val L]
    rw [hd]
    rfl
  slot := i.val.2

def fullOrder (L : Layers n q) : List (Location L) :=
  (((List.finRange L.length).flatMap fun j => (List.finRange n).map fun i => (j, i)).filterMap
    fun i => if hi : (supportAt L i).Nonempty then some ⟨i, hi⟩ else none).reverse

def chronologicalFaults {L : Layers n q} (x : History (fun i : Location L => FaultLabel i)) :
    List (Location L) :=
  (fullOrder L).filter fun i => decide (i ∈ faults x)

structure Experiment (C : Code n (fun _ => 2) K 1) (q h : ℕ) where
  layers : Layers n q
  depth : layers.length ≤ h
  logical : Operator (Fin K)
  exactAction : Implements C (layerSequenceEval layers) logical
  law : Law (fun i : Location layers => FaultLabel i)

end CriticalDepth.FaultNativeModel

namespace CriticalDepth.FaultFirstBadOrder

open Matrix Filter Asymptotics
open CriticalDepth.IndependentFaultHistories CriticalDepth.EncodedFaultRecovery

variable {Phys Log Loc : Type*} [Fintype Phys] [DecidableEq Phys]
variable [Fintype Log] [DecidableEq Log] [Nonempty Log]
variable [Fintype Loc] [DecidableEq Loc]
variable {Label : Loc → Type*} [∀ i, Fintype (Label i)] [∀ i, DecidableEq (Label i)]

/-- All histories through order m meet the same Knill–Laflamme condition. -/
def correctableThrough (A : History Label → Matrix Phys Log ℂ) (m : ℕ) : Prop :=
  ∀ x y, (faults x).card ≤ m → (faults y).card ≤ m →
    ∃ z : ℂ, (A x).conjTranspose * A y = z • (1 : Matrix Log Log ℂ)

def firstUncorrectableOrder (A : History Label → Matrix Phys Log ℂ) : ℕ∞ := by
  classical
  exact if h : ∃ m, ¬ correctableThrough A m then (Nat.find h : ℕ∞) else ⊤

end CriticalDepth.FaultFirstBadOrder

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
  sorry

/-- Theorem 1. Detection on all sets of size below d suffices. -/
theorem finite_below_distance (C : Code n dim K g)
    (hn : 1 ≤ n) (hK : 2 ≤ K) (hg : 1 ≤ g) (hd : 2 ≤ d)
    (hD : DetectsBelow C d) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hb : h < criticalDepth q d) :
    (nativeLogicalImage C.encoding q h).Finite ∧ ¬ Dense (nativeLogicalImage C.encoding q h) := by
  sorry

/-- Theorem 1, bare distance. No hypothesis on dressed distance is needed. -/
theorem finite_below_bare (C : Code n (fun _ => 2) K g) (G : PauliGroupOn n)
    (hK : 2 ≤ K) (hg : 1 ≤ g) (hq : 2 ≤ q) (hG : GaugeSystem C.encoding G)
    (hm : ∀ p, BareLogical C.encoding G p → d ≤ (pauliSupport p).card)
    (hb : h < criticalDepth q d) : (nativeLogicalImage C.encoding q h).Finite := by
  sorry

/-- Theorem 2(1). A closed circle occurs at the first infinite depth. -/
theorem bare_threshold (C : Code n (fun _ => 2) K g) (G : PauliGroupOn n)
    (hn : 1 ≤ n) (hK : 2 ≤ K) (hg : 1 ≤ g) (hq : 2 ≤ q)
    (hd : 2 ≤ d) (hG : GaugeSystem C.encoding G) (hm : BareMinimum C.encoding G d) :
    nativeCriticalDepth C.encoding q = (criticalDepth q d : ℕ∞) ∧
      ∃ S : Subgroup (PU (Fin K)), IsClosed (S : Set (PU (Fin K))) ∧ S ≠ ⊥ ∧
        Nonempty (Circle ≃ₜ* S) ∧ (S : Set (PU (Fin K))) ⊆
          nativeLogicalImage C.encoding q (criticalDepth q d) := by
  sorry

/-- Theorem 2(1) for stabilizer subspaces using ordinary distance. -/
theorem subspace_threshold (C : Code n (fun _ => 2) (2^k) 1)
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hq : 2 ≤ q) (hs : IsStabilizer C)
    (hD : HasActualDistance C d) :
    nativeCriticalDepth C.encoding q = (criticalDepth q d : ℕ∞) ∧
      ∃ S : Subgroup (PU (Fin (2^k))), IsClosed (S : Set (PU (Fin (2^k)))) ∧ S ≠ ⊥ ∧
        Nonempty (Circle ≃ₜ* S) ∧ (S : Set (PU (Fin (2^k)))) ⊆
          nativeLogicalImage C.encoding q (criticalDepth q d) := by
  sorry

/-- Theorem 2(2). Exact generation allows words of arbitrary finite length. -/
theorem exact_generation (C : Code n dim K g) (hK : 2 ≤ K) (hg : 1 ≤ g) (q : ℕ) :
    nativeExactDepth C.encoding q = max (nativeCriticalDepth C.encoding q)
      (nativeDenseDepth C.encoding q) := by
  sorry

/-- Proposition 1. At each depth the set is finite. Its union is countable. -/
theorem single_fault_finiteness (C : Code n (fun _ => 2) K 1) (hK : 2 ≤ K) (q : ℕ) :
    (∀ h : ℕ, (pauliSafeImage C.encoding q h).Finite) ∧
    (⋃ h : ℕ, pauliSafeImage C.encoding q h).Countable := by
  sorry

/-- Outside the detection set, every implementation has linear optimal loss. -/
theorem linear_infidelity (C : Code n (fun _ => 2) K 1)
    (hK : 2 ≤ K) (L : QLayers n q h) (H : ℕ) (hh : h ≤ H)
    (W : Matrix.unitaryGroup (Fin K) ℂ) (Z : Matrix.unitaryGroup (Fin 1) ℂ)
    (hw : circuitEval L * C.encoding = C.encoding * (W.val ⊗ₖ Z.val))
    (hout : projectiveMk (Fin K) W ∉ pauliSafeImage C.encoding q H)
    (μ : Law (fun i : Location ((List.finRange h).map L) => FaultLabel i)) :
    circuitInfidelity C ((List.finRange h).map L) μ =Θ[𝓝[>] (0 : ℝ)] fun p => p := by
  sorry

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
  sorry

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
  sorry

/-- Appendix C. The first failed joint Knill–Laflamme test gives the exact error order. -/
theorem first_failure (C : Code n (fun _ => 2) K 1) (hK : 2 ≤ K)
    (L : Layers n q) (μ : Law (fun i : Location L => FaultLabel i)) :
    FaultExponent.exponent (circuitInfidelity C L μ) =
      firstUncorrectableOrder (encodedBranch C (L := L)) := by
  sorry

/-- Theorem 3. Worst-case entanglement infidelity with optimal terminal recovery. -/
theorem suppression_bounds (C : Code n (fun _ => 2) (2^k) 1) (hs : IsStabilizer C)
    (hD : HasActualDistance C d) (hd : 2 ≤ d) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    (lowerEnvelope q d h : ℕ∞) ≤ perCodeExponent C q h ∧
      perCodeExponent C q h ≤ (upperEnvelope q d h : ℕ∞) := by
  sorry

/-- Theorem 3. When the upper bound is one, every such code attains it. -/
theorem suppression_one (C : Code n (fun _ => 2) (2^k) 1) (hs : IsStabilizer C)
    (hD : HasActualDistance C d) (hd : 2 ≤ d) (hq : 2 ≤ q) (hh : 1 ≤ h)
    (hsmall : d ≤ 2 * q ^ ceilHalf h) : perCodeExponent C q h = 1 := by
  sorry

/-- Pointwise sharpness. The rectangular Shor witness can depend on q and h. -/
theorem rectangular_lower (d q h : ℕ) (hd : 2 ≤ d) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    ∃ C : Code (lowerEnvelope q d h * (q^h + q) * d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧
      perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) := by
  sorry

/-- A single square Shor witness in the full-block and equal-bound cases. -/
theorem square_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : Code (d * d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧ ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
      (h = 1 ∨ lowerEnvelope q d h = upperEnvelope q d h ∨ (q^h + q) ∣ d) →
      perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) := by
  sorry

/-- A fixed high-rate witness for upper saturation and physical rigidity when q^h ≤ R. -/
theorem uniform_upper_rigidity (R : ℕ) (hR : 2 ^ 20 ≤ R) :
    ∃ (k : ℕ) (C : Code (R^12) (fun _ => 2) (2^k) 1),
      k = R^12 - R^4 - R^6 ∧ IsStabilizer C ∧ HasActualDistance C (R^2) ∧
      ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → q^h ≤ R →
        perCodeExponent C q h = (upperEnvelope q (R^2) h : ℕ∞) ∧
        ∀ (L : Layers (R^12) q), L.length ≤ h → ∀ W, Implements C (layerSequenceEval L) W →
          ∃ (x z : Fin (R^12) → SinglePauli) (a : ℂˣ), star (a : ℂ) * (a : ℂ) = 1 ∧
            layerSequenceEval L = (a : ℂ) • tensorEntries (fun i => (x i).matrix * (z i).matrix) := by
  sorry

/-- Appendix G. Elongated Bacon–Shor codes separate continuous and dense control. -/
theorem elongated_thresholds (m b : ℕ) (hm : 1 ≤ m) (hmb : m ≤ b) (hq : 2 ≤ q)
    (hsize : (m+1)*q^(criticalDepth q (m+1)) < b+1) :
    ∃ C : Code ((m+1)*(b+1)) (fun _ => 2) 2 (2^(m*b)),
      HasActualDistance C (m+1) ∧
      nativeCriticalDepth C.encoding q = (criticalDepth q (m+1) : ℕ∞) ∧
      nativeCriticalDepth C.encoding q < nativeDenseDepth C.encoding q ∧
      nativeDenseDepth C.encoding q = nativeExactDepth C.encoding q := by
  sorry

/-- Appendix H. The 37-qubit construction separates density from exact generation. -/
theorem thirty_seven :
    ∃ C : Code 37 (fun _ => 2) 2 1, HasActualDistance C 7 ∧
      nativeDenseDepth C.encoding 3 = 1 ∧ nativeCriticalDepth C.encoding 3 = 3 ∧
      nativeExactDepth C.encoding 3 = 3 := by
  sorry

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
  sorry

/-- Theorems 3 and 4. All eligible code lengths, with one witness for all arities and depths. -/
theorem css_rigidity_and_saturation :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ d : ℕ, 2 ≤ d → d * Nat.clog 2 d ≤ M →
      ∃ (k : ℕ) (C : Code (M^6) (fun _ => 2) (2^k) 1),
        k = M^6 - M^2 - M^4 ∧ IsCSSCode C ∧ IsStabilizer C ∧ HasActualDistance C d ∧
        (∀ q h : ℕ, 1 ≤ q → 2 * q ^ ceilHalf h < d → PhysicalPauli C q h) ∧
        ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  sorry

/-- Theorem 3. Arbitrarily high rate at each fixed distance, including distance two. -/
theorem css_high_rate (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (n k : ℕ) (C : Code n (fun _ => 2) (2^k) 1),
      N < n ∧ 1 - ε < (k : ℝ) / (n : ℝ) ∧ IsCSSCode C ∧ IsStabilizer C ∧
      HasActualDistance C d ∧ ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
        perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  sorry

/-- Appendix J. The dressed and bare distances and a minimum-weight protected pair. -/
theorem gauge_separation (r M : ℕ) (hr : 2 ≤ r) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
      GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
      (∃ X Z : Fin (M*r*r) → SinglePauli,
        BareLogical C.encoding G X ∧ BareLogical C.encoding G Z ∧
        (pauliSupport X).card = M*r ∧ (pauliSupport Z).card = M*r ∧
        pauliMatrix 0 X * pauliMatrix 0 Z = -(pauliMatrix 0 Z * pauliMatrix 0 X)) ∧
      ∀ q : ℕ, 2 ≤ q → nativeCriticalDepth C.encoding q = (criticalDepth q (M*r) : ℕ∞) := by
  sorry

/-- Appendix J. Increasing the gauge dimension at fixed dressed distance delays onset. -/
theorem gauge_delay (r q H : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ M : ℕ, 3 ≤ M ∧ Odd M ∧
      ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
        GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
        (H : ℕ∞) < nativeCriticalDepth C.encoding q ∧ nativeCriticalDepth C.encoding q < ⊤ := by
  sorry

/-- Appendix K. A nonstabilizer subspace code with prescribed onset and exact depth. -/
theorem delayed_control (r R q : ℕ) (hr : 2 ≤ r) (hrR : r < R) (hq : 2 ≤ q) :
    ∃ C : Code (1 + (R^2 + 1) * q^(criticalDepth q R - 1) + R^2) (fun _ => 2) 2 1,
      ¬ IsStabilizer (k := 1) C ∧ HasActualDistance C r ∧
      nativeCriticalDepth C.encoding q = (criticalDepth q R : ℕ∞) ∧
      nativeExactDepth C.encoding q = (criticalDepth q R : ℕ∞) := by
  sorry

/-- Appendix K. At fixed distance the finite onset depth has no upper bound. -/
theorem delayed_unbounded (r q H : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ n : ℕ, ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧
      HasActualDistance C r ∧ (H : ℕ∞) < nativeCriticalDepth C.encoding q ∧
      nativeCriticalDepth C.encoding q = nativeExactDepth C.encoding q ∧
      nativeExactDepth C.encoding q < ⊤ := by
  sorry

/-- Appendix K. Taking R equal to two to the power r gives linear growth at fixed arity. -/
theorem delayed_linear (r q : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ n t : ℕ, ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧
      HasActualDistance C r ∧ nativeCriticalDepth C.encoding q = (t : ℕ∞) ∧
      nativeExactDepth C.encoding q = (t : ℕ∞) ∧ 2*r ≤ q * (t+1) ∧ t < 2*r := by
  sorry

/-- Appendix K. Even an eventual affine upper bound in the logarithm fails. -/
theorem delayed_beyond_log (q A B N : ℕ) (hq : 2 ≤ q) :
    ∃ r n : ℕ, N < r ∧ 2 ≤ r ∧
      ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧ HasActualDistance C r ∧
        ((A * Nat.clog q r + B : ℕ) : ℕ∞) < nativeCriticalDepth C.encoding q ∧
        nativeCriticalDepth C.encoding q = nativeExactDepth C.encoding q ∧
        nativeExactDepth C.encoding q < ⊤ := by
  sorry

end CircuitDepth
