module

public import Depth.FaultFirstBadOrder
public import Depth.FaultWindow
public import Depth.FaultNativeModel

/-!
# Single-fault detection and first-order loss

The empty history and each one-location history must be jointly
correctable to suppress the linear term. We recover every Pauli test
from these pairs, for each particular realization of the logical gate.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix ReviewV2 FaultCircuitSupport FaultHistoryGeometry FaultNativeModel
open IndependentFaultHistories FaultFirstBadOrder Asymptotics
open scoped Kronecker Topology
set_option maxHeartbeats 1200000

variable {n K q h : ℕ} (C : Code n (fun _ => 2) K 1)

theorem kl_one_location {L : Layers n q} (i : Location L) (p : FaultLabel i)
    (hok : correctableThrough (encodedBranch C (L := L)) 1) :
    IsScalar (C.encoding.conjTranspose *
      propagate (layerSequenceEval (insertion L i).after) (physicalFault i p) * C.encoding) := by
  classical
  let x : History (fun j : Location L => FaultLabel j) := fun _ => none
  let y : History (fun j : Location L => FaultLabel j) := Function.update x i (some p)
  have hx : faults x = ∅ := by ext j; simp [faults,x]
  have hy : faults y = {i} := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [faults,y]
    · simp [faults,y,x,hji]
  have ho : chronologicalFaults y = [i] := by
    have nd : (chronologicalFaults y).Nodup := (fullOrder_nodup L).filter _
    have hi : i ∈ chronologicalFaults y := by
      simp [chronologicalFaults,mem_fullOrder,hy]
    by_contra hne
    rcases (nd.ne_singleton_iff i).mp hne with hn | ⟨j,hj,hji⟩
    · simp [hn] at hi
    · have hmem := mem_chronologicalFaults y j hj
      simp [hy,hji] at hmem
  have hx' : encodedBranch C x = C.encoding := by
    simp [encodedBranch,outputHistory,chronologicalFaults,hx]
  have hy' : encodedBranch C y =
      propagate (layerSequenceEval (insertion L i).after) (physicalFault i p) * C.encoding := by
    simp [encodedBranch,outputHistory,ho,outputFault,y]
  obtain ⟨z,hz⟩ := hok x y (by simp [hx]) (by simp [hy])
  rw [hx',hy',← Matrix.mul_assoc] at hz
  exact ⟨z,hz⟩

theorem kl_one_split (a : Layers n q) (U : Layer n (fun _ => 2) q) (b : Layers n q)
    (hok : correctableThrough (encodedBranch C (L := a ++ U :: b)) 1)
    (j : Fin n) (p : Fin n → SinglePauli) (hne : (pauliSupport p).Nonempty)
    (hs : pauliSupport p ⊆ U.support j) :
    IsScalar (C.encoding.conjTranspose * propagate (layerSequenceEval b) (pauliMatrix 0 p) *
      C.encoding) := by
  let T : Layers n q := a ++ U :: b
  let t : Fin T.length := ⟨a.length, by simp [T]⟩
  have hS : supportAt T (t,j) = U.support j := by
    simp [supportAt, T, t, List.getElem_append_right]
  let i : Location T := ⟨(t,j), hS.symm ▸ (hne.mono hs)⟩
  have ht : (insertion T i).after = b := by
    simp [insertion,i,t,T,List.drop_append]
  have hsub : pauliSupport p ⊆ supportAt T i.val := hS.symm ▸ hs
  have hnot : (fun x : supportAt T i.val => p x.val) ≠ fun _ => .I := by
    intro h
    obtain ⟨u,hu⟩ := hne
    exact (Finset.mem_filter.mp hu).2 (congrFun h ⟨u,hsub hu⟩)
  let r : FaultLabel i := ⟨fun x => p x.val, hnot⟩
  have hp : physicalFault i r = pauliMatrix 0 p := by
    unfold physicalFault
    congr 1
    funext u
    by_cases hu : u ∈ supportAt T i.val
    · simp [extendLocalPauli,hu,r]
    · have hpu : p u = .I := by
        by_contra hn
        exact hu (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
      simp [extendLocalPauli,hu,hpu]
  simpa only [ht,hp] using kl_one_location C i r hok

theorem outside_detection_linear (hK : 2 ≤ K) (L : QLayers n q h) (H : ℕ) (hh : h ≤ H)
    (W : Matrix.unitaryGroup (Fin K) ℂ) (Z : Matrix.unitaryGroup (Fin 1) ℂ)
    (hw : circuitEval L * C.encoding = C.encoding * (W.val ⊗ₖ Z.val))
    (hout : projectiveMk (Fin K) W ∉ pauliSafeImage C.encoding q H)
    (μ : Law (fun i : Location ((List.finRange h).map L) => FaultLabel i)) :
    circuitInfidelity C ((List.finRange h).map L) μ =Θ[𝓝[>] (0 : ℝ)] fun p => p := by
  let T := (List.finRange h).map L
  have hbad : ¬ correctableThrough (encodedBranch C (L := T)) 1 := by
    intro hok
    apply hout
    refine ⟨h,hh,L,?_,W,Z,hw,rfl⟩
    intro a i b hx j p hne hs
    have hsplit : T = a.map L ++ L i :: b.map L := by
      simp only [T,hx,List.map_append,List.map_cons]
    rw [hsplit] at hok
    exact kl_one_split C _ _ _ hok j p hne hs
  let _ : NeZero K := ⟨by omega⟩
  have hgood : ∀ j < 1, correctableThrough (encodedBranch C (L := T)) j := by
    intro j hj
    have : j = 0 := by omega
    subst j
    exact correctableThrough_zero _ (encodedBranch_isometry C)
  simpa only [pow_one,circuitInfidelity] using
    (historyErrors_isTheta_of_first_failure μ _ (encodedBranch_isometry C) 1 hgood hbad).1

end CriticalDepth.Manuscript
