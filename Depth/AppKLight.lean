module

public import Depth.AppKMarker

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# Avoiding a prescribed set of input sites

If T is larger than the forward cone of S, some output marker in T has
a backward cone disjoint from S. This applies even if the slots of each
native layer are given in an arbitrary order.
-/

variable {n q h : ℕ}
abbrev Layers (n q : ℕ) := List (Layer n (fun _ => 2) q)
variable {S F T : Finset (Fin n)}

theorem layer_disjoint (L : Layer n (fun _ => 2) q)
    (h : Disjoint (L.lightCone S) F) : Disjoint S (L.adjoint.lightCone F) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx he
  rcases Finset.mem_union.mp he with hF | hF
  · exact Finset.disjoint_left.mp h (Finset.mem_union_left _ hx) hF
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hF
  obtain ⟨y,hy,hyF⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  have hx' : x ∈ L.support i.rev := hxi
  have hy' : y ∈ L.support i.rev := hy
  apply Finset.disjoint_left.mp h _ hyF
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.rev,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨x,hx',hx⟩⟩,hy'⟩)

theorem cone_append (xs ys : Layers n q) (S : Finset (Fin n)) :
    layerSequenceCone (xs ++ ys) S = layerSequenceCone ys (layerSequenceCone xs S) := by
  induction xs generalizing S with
  | nil => rfl
  | cons l xs ih => exact ih _

theorem cone_disjoint (L : Layers n q)
    (h : Disjoint (layerSequenceCone L S) F) :
    Disjoint S (layerSequenceCone (L.reverse.map Layer.adjoint) F) := by
  induction L generalizing S with
  | nil => exact h
  | cons l L ih =>
    rw [List.reverse_cons,List.map_append,cone_append]
    exact layer_disjoint l (ih (S := l.lightCone S) h)

def pull (U : Operator (QubitBasis n)) (i : Fin n) : Operator (QubitBasis n) :=
  U.conjTranspose * marker i * U

theorem avoid (L : Layers n q) (hq : 1 ≤ q) (h : q^L.length * S.card < T.card) :
    ∃ i ∈ T, SupportedOn (pull (layerSequenceEval L) i) Sᶜ := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((layerSequenceCone_card_le L S hq).trans_lt h)
  have hd := cone_disjoint (S := S) (F := {i}) L (by simpa using hn)
  have ho := layerSequence_conjugate_supportedOn (L.reverse.map Layer.adjoint) {i}
    (marker_supported i)
  rw [layerSequenceEval_reverse_adjoint,star_eq_conjTranspose,conjTranspose_conjTranspose] at ho
  exact ⟨i,hi,ho.mono fun j hj => Finset.mem_compl.mpr (fun hS =>
    Finset.disjoint_left.mp hd hS hj)⟩

theorem from_native {c : NativeCircuit n (fun _ => 2) h} (hc : NativeCircuitAllowed q c) :
    ∃ L : Layers n q, L.length = h ∧ ProjectivelyEquivalent (nativeCircuitEval c).val (layerSequenceEval L) := by
  let L := List.ofFn fun i => (nativeToLegacyCircuit c hc i).normalized
  refine ⟨L,List.length_ofFn,?_⟩
  rw [← nativeToLegacyCircuit_eval c hc]
  have he : layerSequenceEval L = circuitEval (nativeToLegacyCircuit c hc).normalized := by
    rw [layerSequenceEval_eq_reverse_prod]
    simp only [L, List.map_ofFn, Function.comp_def, ArbitraryCircuit.normalized, circuitEval]
  rw [he]
  exact arbitraryCircuit_normalization_phase _

theorem avoid_native {c : NativeCircuit n (fun _ => 2) h} (hc : NativeCircuitAllowed q c)
    (hq : 1 ≤ q) (hsize : q^h * S.card < T.card) :
    ∃ i ∈ T, SupportedOn (pull (nativeCircuitEval c).val i) Sᶜ := by
  obtain ⟨L,hlen,z,hz,hphase⟩ := from_native hc
  obtain ⟨i,hi,hs⟩ := avoid (S := S) (T := T) L hq (by rwa [hlen])
  refine ⟨i,hi,?_⟩
  unfold pull at *
  rw [hphase,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hz,one_smul]
  exact hs

end CriticalDepth.Delayed
