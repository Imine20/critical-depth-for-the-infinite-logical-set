module

public import Depth.NewCSSRank
public import Depth.NewCSSSketch

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


/-! Counting the exceptional matrices by rank. -/

theorem scaled_union {X I : Type*} [Finite X] [Finite I] (P : X → Prop)
    (Y : I → X → Prop) (k s : ℕ) (hi : Nat.card I ≤ 2^k) (h : ∀ x, P x → ∃ i, Y i x)
    (hy : ∀ i, Nat.card {x // Y i x} * 2^(s+k) ≤ Nat.card X) :
    Nat.card {x // P x} * 2^s ≤ Nat.card X := by
  classical
  let _ := Fintype.ofFinite I
  let f : {x // P x} → Σ i : I, {x // Y i x} := fun x =>
    ⟨(h _ x.property).choose, x.val, (h _ x.property).choose_spec⟩
  have hinj : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun p : Σ i : I, {x // Y i x} => p.2.val) he)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^k by positivity)
  rw [Nat.mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective f hinj)).trans ?_
  rw [Nat.card_sigma,Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => hy i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,← Nat.card_eq_fintype_card,mul_comm]
  exact Nat.mul_le_mul_left _ hi

theorem thin_union {X : Type*} [Finite X] (P : X → Prop)
    (Y : Rect n n → X → Prop) (w E : ℕ) (hn : 0 < n) (hne : n ≤ 2^E)
    (hw : w+1 ≤ 2^E)
    (h : ∀ x, P x → ∃ A, A ≠ (0 : Rect n n) ∧ thinRank n w A.rank A ∧ Y A x)
    (hy : ∀ (u : ℕ), 0 < u → ∀ A : Rect n n, thinRank n w u A →
      Nat.card {x // Y A x} * 2^(4+E+u*(2*E*(w+2))) ≤ Nat.card X) :
    Nat.card {x // P x} * 2^4 ≤ Nat.card X := by
  let Z (i : Fin n) (x : X) := ∃ A, thinRank n w (i.val+1) A ∧ Y A x
  apply scaled_union P Z E 4 (by simpa using hne)
  · intro x hx
    obtain ⟨A,ha,ht,hy'⟩ := h x hx
    have hu : 0 < A.rank := by
      by_contra! hz
      have hk : A.mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
      apply ha
      have he := LinearMap.range_eq_bot.mp hk
      rw [← show A.mulVecLin.toMatrix' = A from LinearMap.toMatrix'_toLin' A,he,map_zero]
    have hle : A.rank ≤ n := A.rank_le_width
    exact ⟨⟨A.rank-1,by omega⟩,A,⟨by simp [Nat.sub_add_cancel hu],ht.2⟩,hy'⟩
  · intro i
    apply scaled_union (Z i) (fun A : {A // thinRank n w (i.val+1) A} => Y A.val)
      _ _ (thinRank_count _ _ _ _ hn hne hw)
    · rintro x ⟨A,ha,hh⟩
      exact ⟨⟨A,ha⟩,hh⟩
    · intro A
      exact hy _ (Nat.succ_pos _) _ A.property

theorem thin_sub_one {w : ℕ} (F : Rect n n)
    (hrow : ∀ i, wordWeight (F.row i) ≤ w)
    (hcol : ∀ i, wordWeight (F.col i) ≤ w) :
    thinRank n (w+1) (F-1).rank (F-1) := by
  have aux (G : Rect n n) (hG : ∀ i, wordWeight (G.row i) ≤ w) (i : Fin n) :
      wordWeight ((G-1).row i) ≤ w+1 := by
    have hSupp (k : Fin n) (hk : k ∉ rowVariables G i) : (G-1).row i k = 0 := by
      have hki : k ≠ i := fun h => hk (h.symm ▸ Finset.mem_insert_self _ _)
      have hz : G i k = 0 := by
        by_contra hn
        exact hk (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      simp [hz,hki.symm]
    exact (wordWeight_le_of_supported hSupp).trans
      ((rowVariables_card G i).trans (Nat.succ_le_succ (hG i)))
  refine ⟨rfl,aux F hrow,?_⟩
  intro i
  have he : (F-1).col i = (Fᵀ - 1).row i := by
    rw [← show (F-1)ᵀ = Fᵀ - 1 from by simp];rfl
  rw [he]; exact aux Fᵀ hcol i

theorem dim_rect (n a : ℕ) : Module.finrank 𝔽 (Rect n a) = n*a := by
  have h := Module.card_eq_pow_finrank (K := 𝔽) (V := Rect n a)
  rw [ZMod.card] at h
  have he : Fintype.card (Rect n a) = 2^(n*a) := by
    change Fintype.card (Fin n → Fin a → 𝔽) = _
    rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,Nat.mul_comm a]
  exact Nat.pow_right_injective (by decide : 1 < (2:ℕ)) (h.symm.trans he)

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
