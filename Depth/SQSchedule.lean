module

public import Depth.SQTransition
public import Depth.SQCounts
public import Depth.ShorIndexedScheduleMasks

/-!
# Complementary fault masks on any number of rows
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

variable {n q h : ℕ}

theorem first_step (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h)
    (A : Finset (Fin n)) (hc : A.card = seeds n q h) :
    ∃ (P : CellParent n q) (D : Finset (Fin n)),
      (∀ i ∈ A, P.Idle i) ∧ Disjoint A D ∧ D.card = count n q h 1 ∧
      P.run (mark Aᶜ) = mark D := by
  have h0 : count n q h 0 = Aᶜ.card := by
    rw [count_zero hn hq hh, Finset.card_compl, Fintype.card_fin, hc]
  obtain ⟨h₁,h₂⟩ := count_one_step n hq h 0
  rw [h0] at h₁ h₂
  obtain ⟨D, hd, hcard⟩ := Finset.exists_subset_card_eq h₁
  obtain ⟨P,_,hmap,hidle⟩ := step q hq ∅ ∅ Aᶜ D (by simp) hd (by simp)
    (by simp) (by rw [hcard]; exact h₂)
  refine ⟨P,D,?_,?_,hcard,hmap⟩
  · intro i hi
    exact hidle i (by simp) (by simpa)
  · exact Finset.disjoint_left.mpr fun _ hi hi' => Finset.mem_compl.mp (hd hi') hi

theorem middle_steps (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h)
    (A D : Finset (Fin n)) (hdis : Disjoint A D)
    (hc : A.card = seeds n q h) (hd : D.card = count n q h 1)
    (j : ℕ) (hj : j ≤ h-2) :
    ∃ (ps : List (CellParent n q)) (X Y : Finset (Fin n)),
      ps.length = j ∧ X.card = count n q h (h-1-j) ∧ Y.card = count n q h (j+1) ∧
      Disjoint X Y ∧ runParents ps (mark A) = mark X ∧ runParents ps (mark D) = mark Y := by
  induction j with
  | zero =>
    exact ⟨[],A,D,rfl,hc.trans (count_seed n hq h).symm,hd,hdis,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨ps, X, Y, hl, hx, hy, hxy, hm, hn'⟩ := ih (by omega)
    let t := h-1-(j+1)
    rw [show h-1-j = t+1 by unfold t; omega] at hx
    obtain ⟨x₁,x₂⟩ := count_one_step n hq h t
    obtain ⟨y₁,y₂⟩ := count_one_step n hq h (j+1)
    have hsum : count n q h t + Y.card ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin,hy]
      have := count_le_half hn hq hh (show 1 ≤ t by unfold t; omega)
      have := count_le_half hn hq hh (show 1 ≤ j+1 by omega)
      omega
    obtain ⟨X',hxx',hx'y,hx'⟩ := exists_disjoint_enlargement X Y hxy _
      (hx.le.trans x₁) hsum
    obtain ⟨Y',hy'y,hy'⟩ := Finset.exists_subset_card_eq (y₁.trans hy.ge)
    obtain ⟨P,hP,hQ,_⟩ := step q hq X X' Y Y' hxx' hy'y hx'y
      (by rw [hx',hx]; exact x₂) (by rw [hy,hy']; exact y₂)
    refine ⟨ps ++ [P],X',Y',by simp [hl],hx',hy',hx'y.mono_right hy'y,?_,?_⟩
    · rw [runParents_append_step, hm, hP]
    · rw [runParents_append_step, hn', hQ]

theorem last_step (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h)
    (X Y : Finset (Fin n)) (hxy : Disjoint X Y)
    (hx : X.card = count n q h 1) (hy : Y.card = seeds n q h) :
    ∃ P : CellParent n q, (∀ i ∈ Y, P.Idle i) ∧ P.run (mark X) = mark Yᶜ := by
  have hxx' : X ⊆ Yᶜ := fun i hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hxy hi)
  have hcap : Yᶜ.card ≤ X.card * q := by
    rw [Finset.card_compl,Fintype.card_fin,hy,hx,← count_zero hn hq hh]
    exact (count_one_step n hq h 0).2
  obtain ⟨P,hmap,_,hidle⟩ := step q hq X Yᶜ ∅ ∅ hxx' (by simp) (by simp) hcap (by simp)
  exact ⟨P,fun i hi => hidle i (by simpa) (by simp),hmap⟩

structure Schedule (n q h : ℕ) where
  first : CellParent n q
  mid : List (CellParent n q)
  last : CellParent n q
  A : Finset (Fin n)
  Y : Finset (Fin n)
  sizeA : A.card = seeds n q h
  sizeY : Y.card = seeds n q h
  len : mid.length = h-2
  idleA : ∀ i ∈ A, first.Idle i
  idleY : ∀ i ∈ Y, last.Idle i
  tail : runParents (mid ++ [last]) (mark A) = mark Yᶜ
  whole : runParents (first :: (mid ++ [last])) 1 = 1

theorem mark_compl (A : Finset (Fin n)) : mark A + mark Aᶜ = 1 :=
  mark_partition_add_eq_one A Aᶜ (Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj hi)
    (fun i => Finset.mem_union.mpr ((em (i ∈ A)).imp_right Finset.mem_compl.mpr))

theorem schedule_nonempty (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h) :
    Nonempty (Schedule n q h) := by
  have hle : seeds n q h ≤ (Finset.univ : Finset (Fin n)).card := by
    have := seeds_le_half hn hq hh
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨A,_,hc⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨F,D,hF,hdis,hd,hD⟩ := first_step hn hq hh A hc
  obtain ⟨ps,X,Y,hl,hx,hy,hxy,hA,hY⟩ := middle_steps hn hq hh A D hdis hc hd (h-2) le_rfl
  rw [show h-1-(h-2) = 1 by omega] at hx
  rw [show h-2+1 = h-1 by omega,count_seed n hq h] at hy
  obtain ⟨L,hL,hX⟩ := last_step hn hq hh X Y hxy hx hy
  have ht : runParents (ps ++ [L]) (mark A) = mark Yᶜ := by
    rw [runParents_append_step,hA,hX]
  refine ⟨⟨F,ps,L,A,Y,hc,hy,hl,hF,hL,ht,?_⟩⟩
  nth_rw 1 [← mark_compl A]
  rw [runParents_add]
  change runParents (ps ++ [L]) (F.run (mark A)) +
    runParents (ps ++ [L]) (F.run (mark Aᶜ)) = _
  rw [idle_mark F A hF,ht,hD,runParents_append_step,hY,idle_mark L Y hL,add_comm,mark_compl]

end CriticalDepth.FaultShorSaturation.Square
