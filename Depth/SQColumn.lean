module

public import Depth.SQSchedule
public import Depth.SQPacking
public import Depth.ShorFaultWitnessAmbiguity

/-!
# Physical implementation of the square schedule
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

open CriticalDepth.FaultCircuitSupport CriticalDepth.ShorFaultWitness
open CriticalDepth.FaultNativeModel

variable {n q g c h : ℕ}

def columnEmb (n : ℕ) (j : Fin c) : Fin n ↪ Fin (n*c) where
  toFun i := (shorSiteEquiv n c).symm (i,j)
  inj' _ _ he := congrArg Prod.fst ((shorSiteEquiv n c).symm.injective he)

def columnSites (j : Fin c) (A : Finset (Fin n)) : Finset (Fin (n*c)) :=
  A.map (columnEmb n j)

@[simp] theorem columnSites_card (j : Fin c) (A : Finset (Fin n)) :
    (columnSites j A).card = A.card := Finset.card_map _

theorem columnSites_mem (j : Fin c) (A : Finset (Fin n)) (z : Fin (n*c)) :
    z ∈ columnSites j A ↔ (shorSiteEquiv n c z).1 ∈ A ∧ (shorSiteEquiv n c z).2 = j := by
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    change ((shorSiteEquiv n c) ((shorSiteEquiv n c).symm (i,j))).1 ∈ A ∧
      ((shorSiteEquiv n c) ((shorSiteEquiv n c).symm (i,j))).2 = j
    simp [hi]
  · rintro ⟨ha,hj⟩
    refine Finset.mem_map.mpr ⟨_,ha,?_⟩
    change (shorSiteEquiv n c).symm ((shorSiteEquiv n c z).1, j) = z
    rw [← hj,Prod.mk.eta,Equiv.symm_apply_apply]

def columnMask (j : Fin c) (A : Finset (Fin n)) : Mask n c :=
  fun ij => if ij.2 = j then mark A ij.1 else 0

theorem column_partition (j : Fin c) (A : Finset (Fin n)) :
    columnMask j A + columnMask j Aᶜ = fullXColumn j := by
  funext ⟨i,k⟩
  by_cases hk : k = j
  · simpa [columnMask,fullXColumn,hk] using congrFun (mark_compl A) i
  · simp [columnMask,fullXColumn,hk]

theorem fullX_column (j : Fin c) (A : Finset (Fin n)) :
    fullX (columnSites j A) = pauliMatrix 0 (physicalXWord (columnMask j A)) := by
  apply ShorFaultWitnessAmbiguity.fullX_eq_physicalXWord
  intro z
  rw [columnSites_mem]
  by_cases he : (shorSiteEquiv n c z).2 = j <;> simp [columnMask,mark,he]

def layout (n c : ℕ) : Fin (n*c) ≃ Fin c × Fin n :=
  (shorSiteEquiv n c).trans (Equiv.prodComm _ _)

def regular (c : ℕ) (P : CellParent n q) : Layer (n*c) (fun _ => 2) q :=
  parentNativeLayer (P.liftCells (layout n c))

theorem eval_regular (c : ℕ) (ps : List (CellParent n q)) :
    layerSequenceEval (ps.map (regular c)) =
      binaryWordOperator (acrossColumnsPhysicalLinearEquiv (columns := c)
        (parentSequenceRun ps)).toEquiv := by
  let p := ps.map fun P => P.liftCells (layout n c)
  have he : parentSequenceRun p = acrossColumnsPhysicalLinearEquiv (columns := c)
      (parentSequenceRun ps) := by
    apply eq_acrossColumnsPhysicalLinearEquiv
    intro x i j
    rw [parentSequenceRun_apply, parentSequenceRun_apply]
    exact runParents_liftCells ps (layout n c) x j i
  rw [← he,← parentNativeSequence_eval]
  unfold p
  rw [List.map_map]
  rfl

theorem propagate_column (j : Fin c) (ps : List (CellParent n q))
    (A B : Finset (Fin n)) (ha : runParents ps (mark A) = mark B) :
    propagate (layerSequenceEval (ps.map (regular c))) (fullX (columnSites j A)) =
      pauliMatrix 0 (physicalXWord (columnMask j B)) := by
  rw [eval_regular,fullX_column,propagate_binaryWordOperator_physicalXWord]
  congr 2
  funext ⟨i,k⟩
  rw [shorWordLinearEquiv_apply,acrossColumnsPhysicalLinearEquiv_apply]
  simp only [shorWordLinearEquiv_symm_apply]
  by_cases he : k = j
  · have hh : parentSequenceRun ps (mark A) = mark B :=
      (parentSequenceRun_apply ps _).trans ha
    simp [columnMask,he,hh]
  · simp [columnMask,he]
    exact congrFun (map_zero (parentSequenceRun ps)) i

def HasSlots (L : Layer n (fun _ => 2) q) (S : Finset (Fin n)) (g : ℕ) : Prop :=
  ∃ B : Packing S g q, ∀ i, ∃ k, L.support k = B.sites i

theorem boundary (P : CellParent n q) (j : Fin c) (A : Finset (Fin n))
    (hq : 2 ≤ q) (hidle : ∀ i ∈ A, P.Idle i)
    (hl : g ≤ A.card) (hu : A.card ≤ g*q) :
    ∃ L : Layer (n*c) (fun _ => 2) q,
      L.eval = (regular c P).eval ∧ HasSlots L (columnSites j A) g := by
  obtain ⟨B⟩ := packing (show 1 ≤ q by omega) (columnSites j A)
    (show g ≤ _ by simpa) (by simpa)
  let Q := P.liftCells (layout n c)
  let M := nativeParentLayer Q.parent Q.untouched Q.arity
  have hdis : ∀ G ∈ M.gates, Disjoint (columnSites j A) G.support := by
    intro G hg
    apply Finset.disjoint_left.mpr
    intro z hz
    have h : Q.Idle z := P.liftCells_idle (layout n c) z
      (hidle _ ((columnSites_mem _ _ _).mp hz).1)
    exact nativeParentLayer_support_avoids_idle _ _ _ z h.1 h.2 G hg
  exact ⟨(B.add M hdis).normalized, B.eval_add M hdis, B, B.slot _ (B.mem M hdis)⟩

theorem depth_one_layer (j : Fin c) (A : Finset (Fin n)) (hq : 2 ≤ q)
    (hl : g ≤ A.card) (hu : A.card ≤ g*q)
    (hl' : g ≤ Aᶜ.card) (hu' : Aᶜ.card ≤ g*q) :
    ∃ L : Layer (n*c) (fun _ => 2) q, L.eval = 1 ∧
      HasSlots L (columnSites j A) g ∧ HasSlots L (columnSites j Aᶜ) g := by
  obtain ⟨B⟩ := packing (show 1 ≤ q by omega) (columnSites j A)
    (show g ≤ _ by simpa) (by simpa)
  obtain ⟨D⟩ := packing (show 1 ≤ q by omega) (columnSites j Aᶜ)
    (show g ≤ _ by simpa) (by simpa)
  let E : Raw (n*c) q := ⟨[],by simp⟩
  have hem : ∀ G ∈ E.gates, Disjoint (columnSites j Aᶜ) G.support := by simp [E]
  let M := D.add E hem
  have hdis : ∀ G ∈ M.gates, Disjoint (columnSites j A) G.support := by
    intro G hG
    change G ∈ (List.finRange g).map D.identityGate ++ [] at hG
    rw [List.append_nil] at hG
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hG
    refine Disjoint.mono_right (D.subset i) ?_
    apply Finset.disjoint_left.mpr
    intro z ha hd
    exact Finset.mem_compl.mp ((columnSites_mem _ _ _).mp hd).1
      ((columnSites_mem _ _ _).mp ha).1
  refine ⟨(B.add M hdis).normalized,?_,⟨B,B.slot _ (B.mem M hdis)⟩,D,D.slot _ ?_⟩
  · rw [B.eval_add]
    unfold M
    rw [D.eval_add,ArbitraryLayer.normalized_eval]
    rfl
  · intro i
    exact List.mem_append_right _ (D.mem E hem i)

end CriticalDepth.FaultShorSaturation.Square
