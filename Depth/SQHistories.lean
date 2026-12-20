module

public import Depth.SQColumn

/-!
# Two histories on the original Shor register
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

open CriticalDepth.FaultCircuitSupport CriticalDepth.ShorFaultWitness
open CriticalDepth.FaultNativeModel CriticalDepth.FaultHistoryGeometry
open CriticalDepth.IndependentFaultHistories

variable {n q g c h : ℕ}

theorem fault_of_slots (L : Layers n q) (ell : Fin L.length)
    (S : Finset (Fin n)) (hs : HasSlots (L.get ell) S g) :
    ∃ x : History (fun t : Location L => FaultLabel t), (faults x).card = g ∧
      outputHistory (insertion L) physicalFault x (chronologicalFaults x) =
        propagate (layerSequenceEval (L.drop (ell.val + 1))) (fullX S) := by
  obtain ⟨B,hB⟩ := hs
  obtain ⟨x,_,hx,he⟩ := exists_singleLayerXHistory_of_supports L ell B.sites
    B.nonempty B.disjoint hB
  rw [Fintype.card_fin] at hx
  rw [B.cover] at he
  exact ⟨x,hx,he⟩

def Pair (L : Layers (n*c) q) (j : Fin c) (g : ℕ) : Prop :=
  ∃ (x y : History (fun t : Location L => FaultLabel t)) (A : Finset (Fin n)),
    (faults x).card = g ∧ (faults y).card = g ∧
    outputHistory (insertion L) physicalFault x (chronologicalFaults x) =
      pauliMatrix 0 (physicalXWord (columnMask j A)) ∧
    outputHistory (insertion L) physicalFault y (chronologicalFaults y) =
      pauliMatrix 0 (physicalXWord (columnMask j Aᶜ))

theorem depth_one (r : Fin n) (j : Fin (c+1)) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    ∃ L : Layers (n*(c+1)) q, L.length = 1 ∧
      Implements (physicalShorCode (columns := c) r) (layerSequenceEval L) 1 ∧
      Pair L j (lowerEnvelope q n 1) := by
  let g := lowerEnvelope q n 1
  have hq2 : 4 ≤ q^1+q := by rw [pow_one]; omega
  have hg : g ≤ n/2 :=
    (ceilDiv_le_iff _ _ _ (by omega : 0 < q^1+q)).mpr
      (le_trans (by omega : n ≤ (n/2)*4) (Nat.mul_le_mul_left _ hq2))
  have hcap : n ≤ g*q + g*q := by
    have := (ceilDiv_le_iff n (q^1 + q) g (by omega)).mp le_rfl
    rwa [pow_one,Nat.mul_add] at this
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq
    (show n/2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
  have hd : Aᶜ.card = n - n/2 := by rw [Finset.card_compl,Fintype.card_fin,ha]
  obtain ⟨U,hu,ha',hd'⟩ := depth_one_layer (g := g) j A hq
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x,hx,hX⟩ := fault_of_slots (g := g) [U] ⟨0, by simp⟩ _ ha'
  obtain ⟨y,hy,hY⟩ := fault_of_slots (g := g) [U] ⟨0, by simp⟩ _ hd'
  refine ⟨[U],rfl,?_,x,y,A,hx,hy,?_,?_⟩
  · refine ⟨isUnitary_one,1,isUnitary_one,?_⟩
    rw [layerSequenceEval,layerSequenceEval,hu,Matrix.one_kronecker_one,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]
  · change _ = propagate (1 : Operator (QubitBasis _)) _ at hX
    simpa only [propagate,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_mul,fullX_column] using hX
  · change _ = propagate (1 : Operator (QubitBasis _)) _ at hY
    simpa only [propagate,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_mul,fullX_column] using hY

theorem scheduled_boundary (P : CellParent n q) (j : Fin c) (A : Finset (Fin n))
    (hq : 2 ≤ q) (hh : 2 ≤ h) (hidle : ∀ i ∈ A, P.Idle i) (ha : A.card = seeds n q h) :
    ∃ L : Layer (n*c) (fun _ => 2) q,
      L.eval = (regular c P).eval ∧ HasSlots L (columnSites j A) (lowerEnvelope q n h) := by
  apply boundary P j A hq hidle
  · rw [ha,← seeds_groups n q (show 1 ≤ h by omega)]
    exact (ceilDiv_le_iff _ _ _ (by omega)).mpr (Nat.le_mul_of_pos_right _ (by omega))
  · rw [ha,← seeds_groups n q (show 1 ≤ h by omega)]
    exact (ceilDiv_le_iff _ _ _ (by omega)).mp le_rfl

theorem depth_many (r : Fin n) (j : Fin (c+1)) (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h) :
    ∃ L : Layers (n*(c+1)) q, L.length = h ∧
      Implements (physicalShorCode (columns := c) r) (layerSequenceEval L) 1 ∧
      Pair L j (lowerEnvelope q n h) := by
  obtain ⟨S⟩ := schedule_nonempty hn hq hh
  obtain ⟨F,hF,hA⟩ := scheduled_boundary S.first j S.A hq hh S.idleA S.sizeA
  obtain ⟨Z,hZ,hY⟩ := scheduled_boundary S.last j S.Y hq hh S.idleY S.sizeY
  let M := S.mid.map (regular (c+1))
  let T := M ++ [Z]
  let L := F :: T
  have hlen : L.length = h := by simp [L,T,M,S.len]; omega
  have heval : layerSequenceEval T =
      layerSequenceEval ((S.mid ++ [S.last]).map (regular (c+1))) := by
    unfold T M
    rw [List.map_append,List.map_singleton,layerSequenceEval_append,layerSequenceEval_append]
    rw [layerSequenceEval,layerSequenceEval,hZ]
    rfl
  have hImpl : Implements (physicalShorCode (columns := c) r) (layerSequenceEval L) 1 := by
    let steps := S.first :: (S.mid ++ [S.last])
    have hT : parentSequenceRun steps 1 = 1 := (parentSequenceRun_apply steps _).trans S.whole
    apply physicalShorCode_implements_one_of_acrossColumns r _ hT
    rw [← eval_regular]
    unfold steps L
    rw [List.map_cons,layerSequenceEval,heval,hF]
    rfl
  let first : Fin L.length := ⟨0,by omega⟩
  let last : Fin L.length := ⟨L.length-1,by omega⟩
  have hlast : L.get last = Z := by
    have hL : L = (F :: M) ++ [Z] := rfl
    have hne : L ≠ [] := by simp [L]
    have hget : L.get last = L.getLast hne := by
      rw [List.get_eq_getElem,List.getLast_eq_getElem]
    rw [hget]
    have ht : L.getLast hne = ((F :: M) ++ [Z]).getLast (by simp) := by simp only [hL]
    rw [ht,List.getLast_append_singleton]
  obtain ⟨x,hcx,hx⟩ := fault_of_slots (g := lowerEnvelope q n h) L first _ hA
  obtain ⟨y,hcy,hy⟩ := fault_of_slots (g := lowerEnvelope q n h) L last
    (columnSites j S.Y) (by rw [hlast]; exact hY)
  refine ⟨L,hlen,hImpl,y,x,S.Y,hcy,hcx,?_,?_⟩
  · have hempty : L.drop (last.val+1) = [] := by
      rw [List.drop_eq_nil_iff]
      change L.length ≤ L.length-1+1
      omega
    rw [hempty,layerSequenceEval] at hy
    simpa only [propagate,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_mul,fullX_column] using hy
  · have htail : L.drop (first.val+1) = T := rfl
    rw [htail,heval] at hx
    exact hx.trans (propagate_column j _ _ _ S.tail)

end CriticalDepth.FaultShorSaturation.Square
