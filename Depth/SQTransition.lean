module

public import Depth.ShorIndexedSchedule
public import Depth.FaultDepthArithmetic

/-!
# Fanout on blocks of unequal size

An injection into the available control/target slots certifies the
arity bound even when some controls have fewer than q − 1 targets.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

private theorem add_self_bit (x : Bit) : x + x = 0 := by
  have ht : (2 : Bit) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

noncomputable def partialParent {ι : Type*} [DecidableEq ι]
    (A A' D D' : Finset ι) (q : ℕ)
    (eA : (A' \ A : Finset ι) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset ι) ↪ D' × Fin (q - 1)) (i : ι) : Option ι :=
  if hi : i ∈ A' \ A then some (eA ⟨i, hi⟩).1.val
  else if hi' : i ∈ D \ D' then some (eD ⟨i, hi'⟩).1.val else none

private theorem partialParent_never_targets_pivot {ι : Type*} [DecidableEq ι]
    (A A' D D' : Finset ι) (q : ℕ)
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (eA : (A' \ A : Finset ι) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset ι) ↪ D' × Fin (q - 1)) :
    ∀ i a, partialParent A A' D D' q eA eD i = some a →
      partialParent A A' D D' q eA eD a = none := by
  classical
  have hnoneA (a : ι) (ha : a ∈ A) :
      partialParent A A' D D' q eA eD a = none := by
    have hnotD : a ∉ D := fun hd => Finset.disjoint_left.mp hA'D (hAA' ha) hd
    simp [partialParent, ha, hnotD]
  have hnoneD (a : ι) (ha : a ∈ D') :
      partialParent A A' D D' q eA eD a = none := by
    have hnotA : a ∉ A' := fun h => Finset.disjoint_left.mp hA'D h (hD'D ha)
    simp [partialParent, ha, hnotA]
  intro i a hp
  by_cases hi : i ∈ A' \ A
  · have he : (eA ⟨i, hi⟩).1.val = a := by simpa [partialParent, hi] using hp
    exact he ▸ hnoneA _ (eA ⟨i, hi⟩).1.property
  · by_cases hi' : i ∈ D \ D'
    · have he : (eD ⟨i, hi'⟩).1.val = a := by simpa [partialParent, hi, hi'] using hp
      exact he ▸ hnoneD _ (eD ⟨i, hi'⟩).1.property
    · simp [partialParent, hi, hi'] at hp

private theorem partial_fanout_expands_A {ι : Type*} [DecidableEq ι]
    (A A' D D' : Finset ι) (q : ℕ)
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (eA : (A' \ A : Finset ι) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset ι) ↪ D' × Fin (q - 1)) :
    fanout (partialParent A A' D D' q eA eD) (mark A) = mark A' := by
  classical
  funext i
  by_cases hi : i ∈ A' \ A
  · have hmem := Finset.mem_sdiff.mp hi
    exact show fanout (partialParent A A' D D' q eA eD) (mark A) i = mark A' i by
      simp [fanout, partialParent, hi, mark, hmem.1, hmem.2, (eA ⟨i, hi⟩).1.property]
  · by_cases hi' : i ∈ D \ D'
    · have hpD : (eD ⟨i, hi'⟩).1.val ∈ D := hD'D (eD ⟨i, hi'⟩).1.property
      have hpA : (eD ⟨i, hi'⟩).1.val ∉ A :=
        fun h => Finset.disjoint_left.mp hA'D (hAA' h) hpD
      have hnotA' : i ∉ A' := fun h => Finset.disjoint_left.mp hA'D h (Finset.mem_sdiff.mp hi').1
      have hnotA : i ∉ A := fun h => hnotA' (hAA' h)
      simp [fanout, partialParent, hi, hi', mark, hnotA', hnotA, hpA]
    · have hm : i ∈ A ↔ i ∈ A' :=
        ⟨fun ha => hAA' ha, fun ha' => by
          by_contra hn
          exact hi (Finset.mem_sdiff.mpr ⟨ha', hn⟩)⟩
      simp [fanout, partialParent, hi, hi', mark, hm]

private theorem partial_fanout_compresses_D {ι : Type*} [DecidableEq ι]
    (A A' D D' : Finset ι) (q : ℕ)
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (eA : (A' \ A : Finset ι) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset ι) ↪ D' × Fin (q - 1)) :
    fanout (partialParent A A' D D' q eA eD) (mark D) = mark D' := by
  classical
  funext i
  by_cases hi : i ∈ A' \ A
  · have hnotD : i ∉ D := Finset.disjoint_left.mp hA'D (Finset.mem_sdiff.mp hi).1
    have hnotD' : i ∉ D' := fun hd => hnotD (hD'D hd)
    have hpD : (eA ⟨i, hi⟩).1.val ∉ D :=
      Finset.disjoint_left.mp hA'D (hAA' (eA ⟨i, hi⟩).1.property)
    simp [fanout, partialParent, hi, mark, hnotD, hnotD', hpD]
  · by_cases hi' : i ∈ D \ D'
    · have hpD : (eD ⟨i, hi'⟩).1.val ∈ D := hD'D (eD ⟨i, hi'⟩).1.property
      have hmem := Finset.mem_sdiff.mp hi'
      simp [fanout, partialParent, hi, hi', mark, hmem.1, hmem.2, hpD, add_self_bit]
    · have hm : i ∈ D ↔ i ∈ D' :=
        ⟨fun hd => by by_contra hnd; exact hi' (Finset.mem_sdiff.mpr ⟨hd, hnd⟩),
          fun hd => hD'D hd⟩
      simp [fanout, partialParent, hi, hi', mark, hm]

variable {n : ℕ}

theorem partialParent_targetCount (q : ℕ) (A A' D D' : Finset (Fin n))
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (eA : (A' \ A : Finset (Fin n)) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset (Fin n)) ↪ D' × Fin (q - 1))
    (a : Fin n) :
    (targetSites (partialParent A A' D D' q eA eD) a).card ≤ q - 1 := by
  classical
  let p := partialParent A A' D D' q eA eD
  let targets := targetSites p a
  have hp (i : targets) : p i.val = some a := (Finset.mem_filter.mp i.property).2
  let offset (i : targets) : Fin (q - 1) :=
    if hi : i.val ∈ A' \ A then (eA ⟨i.val, hi⟩).2
    else if hj : i.val ∈ D \ D' then (eD ⟨i.val, hj⟩).2
    else False.elim (by have h := hp i; simp [p, partialParent, hi, hj] at h)
  have memA (i : targets) (hi : i.val ∈ A' \ A) :
      (eA ⟨i.val, hi⟩).1.val = a := by
    simpa [p, partialParent, hi] using hp i
  have memD (i : targets) (hi : i.val ∉ A' \ A) (hj : i.val ∈ D \ D') :
      (eD ⟨i.val, hj⟩).1.val = a := by
    simpa [p, partialParent, hi, hj] using hp i
  have exc (i : targets) (hi : i.val ∉ A' \ A) : i.val ∈ D \ D' := by
    by_contra hj
    have h := hp i
    simp [p, partialParent, hi, hj] at h
  have hcross (i j : targets) (hi : i.val ∈ A' \ A) (hj : j.val ∉ A' \ A) : False := by
    have ha : a ∈ A := memA i hi ▸ (eA ⟨i.val, hi⟩).1.property
    have hd : a ∈ D' := memD j hj (exc j hj) ▸ (eD ⟨j.val, exc j hj⟩).1.property
    exact Finset.disjoint_left.mp hA'D (hAA' ha) (hD'D hd)
  have hinj : Function.Injective offset := by
    intro i j heq
    by_cases hi : i.val ∈ A' \ A <;> by_cases hj : j.val ∈ A' \ A
    · have hv := eA.injective (Prod.ext (Subtype.ext ((memA i hi).trans (memA j hj).symm))
        (by simpa only [offset, dite_eq_left hi, dite_eq_left hj] using heq))
      exact Subtype.ext (congrArg (fun z : (A' \ A : Finset (Fin n)) => z.val) hv)
    · exact (hcross i j hi hj).elim
    · exact (hcross j i hj hi).elim
    · have hi' := exc i hi
      have hj' := exc j hj
      have hv := eD.injective
        (Prod.ext (Subtype.ext ((memD i hi hi').trans (memD j hj hj').symm))
          (by simpa only [offset, dite_eq_right hi, dite_eq_right hj, dite_eq_left hi',
            dite_eq_left hj'] using heq))
      exact Subtype.ext (congrArg (fun z : (D \ D' : Finset (Fin n)) => z.val) hv)
  simpa [targets, p] using Fintype.card_le_of_injective offset hinj

theorem partialParent_arity (q : ℕ) (hq : 1 ≤ q) (A A' D D' : Finset (Fin n))
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (eA : (A' \ A : Finset (Fin n)) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset (Fin n)) ↪ D' × Fin (q - 1))
    (a : Fin n) :
    (parentSites (partialParent A A' D D' q eA eD) a).card ≤ q := by
  have h := partialParent_targetCount q A A' D D' hAA' hD'D hA'D eA eD a
  unfold parentSites
  exact (Finset.card_insert_le _ _).trans (by omega)

private theorem partial_idle {n q : ℕ} (A A' D D' : Finset (Fin n))
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (eA : (A' \ A : Finset (Fin n)) ↪ A × Fin (q - 1))
    (eD : (D \ D' : Finset (Fin n)) ↪ D' × Fin (q - 1))
    (hun : ∀ i a, partialParent A A' D D' q eA eD i = some a →
      partialParent A A' D D' q eA eD a = none)
    (hq : 1 ≤ q) (i : Fin n) (hiA : i ∉ A') (hiD : i ∉ D) :
    (⟨partialParent A A' D D' q eA eD, hun,
      partialParent_arity q hq A A' D D' hAA' hD'D hA'D eA eD⟩ : CellParent n q).Idle i := by
  classical
  change partialParent A A' D D' q eA eD i = none ∧
    ∀ j, partialParent A A' D D' q eA eD j ≠ some i
  refine ⟨by simp [partialParent, hiA, hiD], ?_⟩
  intro j hj
  by_cases hA : j ∈ A' \ A
  · have he : (eA ⟨j, hA⟩).1.val = i := by simpa [partialParent, hA] using hj
    exact hiA (he ▸ hAA' (eA ⟨j, hA⟩).1.property)
  · by_cases hD : j ∈ D \ D'
    · have he : (eD ⟨j, hD⟩).1.val = i := by simpa [partialParent, hA, hD] using hj
      exact hiD (he ▸ hD'D (eD ⟨j, hD⟩).1.property)
    · simp [partialParent, hA, hD] at hj


theorem step (q : ℕ) (hq : 2 ≤ q) (A A' D D' : Finset (Fin n))
    (hAA' : A ⊆ A') (hD'D : D' ⊆ D) (hA'D : Disjoint A' D)
    (hA : A'.card ≤ A.card * q) (hD : D.card ≤ D'.card * q) :
    ∃ P : CellParent n q, P.run (mark A) = mark A' ∧ P.run (mark D) = mark D' ∧
      ∀ i : Fin n, i ∉ A' → i ∉ D → P.Idle i := by
  have e (U V : Finset (Fin n)) (hu : U ⊆ V) (hv : V.card ≤ U.card * q) :
      Nonempty ((V \ U : Finset (Fin n)) ↪ U × Fin (q-1)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin,
      Finset.card_sdiff_of_subset hu, Nat.mul_sub, mul_one]
    omega
  obtain ⟨eA⟩ := e A A' hAA' hA
  obtain ⟨eD⟩ := e D' D hD'D hD
  have hun := partialParent_never_targets_pivot A A' D D' q hAA' hD'D hA'D eA eD
  refine ⟨⟨partialParent A A' D D' q eA eD, hun,
    partialParent_arity q (by omega) A A' D D' hAA' hD'D hA'D eA eD⟩, ?_, ?_, ?_⟩
  · exact partial_fanout_expands_A A A' D D' q hAA' hD'D hA'D eA eD
  · exact partial_fanout_compresses_D A A' D D' q hAA' hD'D hA'D eA eD
  · exact partial_idle A A' D D' hAA' hD'D hA'D eA eD hun (by omega)

variable {q : ℕ}

theorem idle_mark (P : CellParent n q) (A : Finset (Fin n))
    (ha : ∀ i ∈ A, P.Idle i) : P.run (mark A) = mark A := by
  rw [P.run_apply]
  funext i
  cases hi : P.parent i with
  | none => simp [fanout, hi]
  | some a =>
    have ha' : a ∉ A := fun h => (ha a h).2 i hi
    simp [fanout,hi,mark,ha']

end CriticalDepth.FaultShorSaturation.Square
