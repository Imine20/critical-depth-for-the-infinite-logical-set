module

public import Depth.AppJGauge

/-!
# Adjacent logical pairs generate exactly the even masks
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

variable {m n : ℕ}

theorem site_add (f : Bit → Pattern n) (h : f 0 = fun _ => .I) (a b : Bit) :
    pauliMatrix 0 (f (a+b)) = pauliMatrix 0 (f a) * pauliMatrix 0 (f b) := by
  rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) a with rfl | rfl
  · rw [zero_add,h,ident_word,Matrix.one_mul]
  rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) b with rfl | rfl
  · rw [add_zero,h,ident_word,Matrix.mul_one]
  · rw [twice,h,ident_word,unphased_pauliMatrix_sq]

theorem mask_add (f : Bit → Pattern n) (h : f 0 = fun _ => .I) (a b : Word m) :
    unphasedPauliUnitary (pack (fun i => f ((a+b) i))) =
      unphasedPauliUnitary (pack (fun i => f (a i))) *
        unphasedPauliUnitary (pack (fun i => f (b i))) := by
  apply Subtype.ext
  change pauliMatrix 0 (pack (fun i => f ((a+b) i))) =
    pauliMatrix 0 (pack (fun i => f (a i))) * pauliMatrix 0 (pack (fun i => f (b i)))
  rw [block_pauli,block_pauli,block_pauli,block_mul]
  simp only [Pi.add_apply,site_add f h]

def adjacent (i : Fin m) : Word m := singleton i.castSucc + singleton i.succ

theorem parity_adjacent (i : Fin m) : parity (adjacent i) = 0 := by
  rw [adjacent,parity_add,parity_singleton,parity_singleton,twice]

/-- Summing adjacent edges along a path from block zero gives a pair of flips
at the endpoints. The sum of these paths realizes any even mask. -/
theorem even_of_adjacent {H : Type} [Group H] (K : Subgroup H)
    (f : Word m → H) (hf : ∀ a b, f (a+b) = f a * f b)
    (h : ∀ i, f (adjacent i) ∈ K) (a : Word m) (ha : parity a = 0) : f a ∈ K := by
  have hzero : f 0 ∈ K := by
    have he : f 0 = 1 := by
      apply mul_left_cancel (a := f 0)
      rw [← hf,zero_add,mul_one]
    rw [he]
    exact K.one_mem
  have hp (i : Fin (m+1)) : f (singleton 0 + singleton i) ∈ K := by
    induction i using Fin.induction with
    | zero => rwa [word_twice]
    | succ i ih =>
      have t := K.mul_mem ih (h i)
      rw [← hf,adjacent,add_assoc,← add_assoc (singleton i.castSucc),word_twice,zero_add] at t
      exact t
  let d (i : Fin (m+1)) : Word m := a i • singleton 0 + a i • singleton i
  have hs : ∑ i, d i = a := by
    unfold d
    rw [Finset.sum_add_distrib,← Finset.sum_smul,show (∑ i, a i) = 0 from ha,
      zero_smul,zero_add]
    funext i
    simp [Finset.sum_apply,singleton,mul_ite]
  have hm (s : Finset (Fin (m+1))) : f (∑ i ∈ s, d i) ∈ K := by
    induction s using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,hf]
      refine K.mul_mem ?_ ih
      rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) (a i) with he | he
      · simpa only [d,he,zero_smul,zero_add] using hzero
      · simpa only [d,he,one_smul] using hp i
  rw [← hs]
  exact hm _

def adjacentGenerators (m r : ℕ) :
    Set (Matrix.unitaryGroup (Register m (area r)) ℂ) :=
  {U | ∃ i : Fin m, U = unphasedPauliUnitary (X r (adjacent i)) ∨
    U = unphasedPauliUnitary (Z r (adjacent i))}

theorem adjacent_closure (m r : ℕ) :
    Subgroup.closure (pairGenerators m r) = Subgroup.closure (adjacentGenerators m r) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro U ⟨a,ha,rfl|rfl⟩
    · exact even_of_adjacent (Subgroup.closure (adjacentGenerators m r)) (fun b => unphasedPauliUnitary (X r b))
        (mask_add (xSite r) (by simp [xSite]))
        (fun i => Subgroup.subset_closure ⟨i,Or.inl rfl⟩) a ha
    · exact even_of_adjacent (Subgroup.closure (adjacentGenerators m r)) (fun b => unphasedPauliUnitary (Z r b))
        (mask_add (zSite r) (by simp [zSite]))
        (fun i => Subgroup.subset_closure ⟨i,Or.inr rfl⟩) a ha
  · apply Subgroup.closure_mono
    rintro U ⟨i,h⟩
    exact ⟨adjacent i,parity_adjacent i,h⟩

/-- The gauge group is obtained by adjoining only the two neighboring
logical pairs along each edge of the chain of blocks. -/
theorem gauges_eq_adjacent (hm : Odd (m+1)) (r : ℕ) :
    gauges hm r = fixedPaulis (V hm r) ⊔ Subgroup.closure (adjacentGenerators m r) := by
  rw [gauges,adjacent_closure]

end CriticalDepth.AppendixJ
