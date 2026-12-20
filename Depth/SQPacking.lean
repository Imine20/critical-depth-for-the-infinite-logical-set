module

public import Depth.ShorGroupedCircuit
public import Depth.FaultDepthArithmetic

/-!
# Grouping idle wires into nonempty identity gates

An explicit identity on a nonempty support is a noise location in the
paper's model. Inserting such gates changes neither the ideal map nor
the number of layers.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

variable {n q g : ℕ}

structure Packing (S : Finset (Fin n)) (g q : ℕ) where
  sites : Fin g → Finset (Fin n)
  nonempty : ∀ i, (sites i).Nonempty
  arity : ∀ i, (sites i).card ≤ q
  disjoint : ∀ i j, i ≠ j → Disjoint (sites i) (sites j)
  cover : Finset.univ.biUnion sites = S

theorem Packing.subset {S : Finset (Fin n)} (B : Packing S g q) (i : Fin g) :
    B.sites i ⊆ S := by
  intro x hx
  rw [← B.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

theorem packing (hq : 1 ≤ q) (S : Finset (Fin n))
    (hl : g ≤ S.card) (hu : S.card ≤ g * q) : Nonempty (Packing S g q) := by
  induction g generalizing S with
  | zero =>
    have hs : S = ∅ := Finset.card_eq_zero.mp (by simpa using hu)
    subst S
    exact ⟨⟨Fin.elim0,fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩⟩
  | succ g ih =>
    rw [Nat.succ_mul] at hu
    have hgap : g ≤ g*q := Nat.le_mul_of_pos_right _ hq
    let a := max 1 (S.card - g*q)
    have ha : 1 ≤ a ∧ a ≤ q ∧ g + a ≤ S.card ∧ S.card ≤ g*q + a := by
      unfold a
      omega
    obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq (show a ≤ S.card by omega)
    have hr := Finset.card_sdiff_of_subset hA
    obtain ⟨B⟩ := ih (S \ A) (by omega) (by omega)
    let f : Fin (g+1) → Finset (Fin n) := Fin.cons A B.sites
    have f0 : f 0 = A := rfl
    have fs (i : Fin g) : f i.succ = B.sites i := by simp [f]
    have hdis (i : Fin g) : Disjoint A (B.sites i) := by
      apply Finset.disjoint_left.mpr
      intro x hx hi
      exact (Finset.mem_sdiff.mp (B.subset i hi)).2 hx
    refine ⟨⟨f,?_,?_,?_,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [f0]; exact Finset.card_pos.mp (by omega)
      | succ i => rw [fs]; exact B.nonempty _
    · intro i
      cases i using Fin.cases with
      | zero => rw [f0]; omega
      | succ i => rw [fs]; exact B.arity _
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => contradiction
        | succ j => rw [f0,fs]; exact hdis _
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [fs,f0]; exact (hdis _).symm
        | succ j =>
          rw [fs,fs]
          exact B.disjoint i j fun e => hij (congrArg Fin.succ e)
    · ext x
      constructor
      · intro hx
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
        cases i using Fin.cases with
        | zero => rw [f0] at hi; exact hA hi
        | succ i =>
          rw [fs] at hi
          exact (Finset.mem_sdiff.mp (B.subset i hi)).1
      · intro hx
        by_cases h : x ∈ A
        · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,h⟩
        · have hm := Finset.mem_sdiff.mpr ⟨hx,h⟩
          rw [← B.cover] at hm
          obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
          exact Finset.mem_biUnion.mpr ⟨i.succ,Finset.mem_univ _,by rw [fs]; exact hi⟩

abbrev Raw (n q : ℕ) := ArbitraryLayer n (fun _ => 2) q
abbrev Gate (n q : ℕ) := ListGate n (fun _ => 2) q

variable {S : Finset (Fin n)}

def Packing.identityGate (B : Packing S g q) (i : Fin g) : Gate n q :=
  ⟨B.sites i,1,B.arity i,supportedOn_one _,isUnitary_one⟩

def Packing.add (B : Packing S g q) (L : Raw n q)
    (h : ∀ G ∈ L.gates, Disjoint S G.support) : Raw n q where
  gates := (List.finRange g).map B.identityGate ++ L.gates
  disjoint := by
    apply List.pairwise_append.mpr
    refine ⟨?_,L.disjoint,?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_finRange g).imp (fun {i j} hij => B.disjoint i j hij)
    · intro X hX Y hY
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hX
      exact (h Y hY).mono_left (B.subset i)

theorem Packing.eval_add (B : Packing S g q) (L : Raw n q)
    (h : ∀ G ∈ L.gates, Disjoint S G.support) :
    (B.add L h).normalized.eval = L.normalized.eval := by
  rw [ArbitraryLayer.normalized_eval,ArbitraryLayer.normalized_eval]
  change listGateEval (filterNonemptyGates ((List.finRange g).map B.identityGate ++ L.gates)) = _
  generalize List.finRange g = indices
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    have hne : (B.identityGate i).support ≠ ∅ := (B.nonempty i).ne_empty
    simp only [List.map_cons,List.cons_append,filterNonemptyGates,ite_eq_right hne,
      listGateEval_cons, ih]
    exact mul_one _

theorem Packing.mem (B : Packing S g q) (L : Raw n q)
    (h : ∀ G ∈ L.gates, Disjoint S G.support) (i : Fin g) :
    B.identityGate i ∈ (B.add L h).gates :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem Packing.slot (B : Packing S g q) (L : Raw n q) (h : ∀ i, B.identityGate i ∈ L.gates)
    (i : Fin g) : ∃ k, L.normalized.support k = B.sites i :=
  ArbitraryLayer.exists_normalized_support L (B.identityGate i) (h i) (B.nonempty i)

end CriticalDepth.FaultShorSaturation.Square
