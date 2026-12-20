module

public import Depth.NewCSSScale
public import Depth.NewCSSUnion

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


variable {R E : ℕ}

private theorem planted_matrix_oneToOne (p : BW n) :
    Function.Injective (fun G : Fin a → PlantedColumnSpace p => (columnsToWord G).toMatrix') := by
  intro G D he
  funext j
  apply Subtype.ext
  funext i
  have hk := congrArg (fun M : Matrix (Fin n) (Fin a) CSSBit => M i j) he
  change (columnsToWord G).toMatrix' i j = (columnsToWord D).toMatrix' i j at hk
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply] at hk
  let y : Fin a → CSSBit := Pi.single j 1
  have hG (E : Fin a → PlantedColumnSpace p) : columnsToWord E y = (E j).val := by
    change (∑ k, y k • (E k).val) = _
    dsimp only [y]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  change columnsToWord G y i = columnsToWord D y i at hk
  rw [hG, hG] at hk
  exact hk


theorem planted_linear_solution_count (p : BW n) (hp : p ≠ 0)
    (F : Rect n n) (S : Rect a a) (_hn : 0 < n)
    (hF : Function.Surjective F.mulVec) (hS : S ≠ 1) (s : ℕ)
    (hs : 2*(a+s) ≤ n + (F-1).rank*a/2) :
    Nat.card {G : XCheckSample p a // F * (columnsToWord G).toMatrix' =
      (columnsToWord G).toMatrix' * S} * 2^s ≤ Nat.card (XCheckSample p a) := by
  classical
  let T := intertwinerMap F S
  have he : Nat.card (XCheckSample p a) = 2^((n-1)*a) := by
    rw [show XCheckSample p a = (Fin a → PlantedColumnSpace p) from rfl,
      Nat.card_fun,Nat.card_fin,card_planted_columnSpace p hp,← pow_mul]
  let Y := {G : XCheckSample p a // F * (columnsToWord G).toMatrix' =
      (columnsToWord G).toMatrix' * S}
  let f : Y → T.ker := fun G => ⟨(columnsToWord G.val).toMatrix',sub_eq_zero.mpr G.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (planted_matrix_oneToOne p (congrArg (fun k : T.ker => k.val) h))
  have h1 : n ≤ Module.finrank 𝔽 T.range := range_intertwiner_large F S hF hS
  have h2 : (F-1).rank * a ≤ 2 * Module.finrank 𝔽 T.range := rank_intertwiner F S hF
  have h3 : a+s ≤ Module.finrank 𝔽 T.range := by omega
  have h4 : a+s ≤ n*a := h3.trans (T.finrank_range_le.trans_eq (dim_rect n a))
  rw [he]
  apply (Nat.mul_le_mul_right (2^s) ((Nat.card_le_card_of_injective f hi).trans
    (card_binary_linearMap_kernel_bound T _ _ (dim_rect n a) h3))).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.sub_mul, one_mul]; omega

theorem scale_rank_slack (g : Scale n a b R E) {u : ℕ} (hu : 1 ≤ u) :
    20 * (4+E+u*(2*E*(R+1+2))+1) ≤ u*a := by
  have he := Nat.mul_le_mul_left u g.rank
  have he' := Nat.mul_le_mul_right (20*(E+5)) hu
  nlinarith only [he,he']

theorem planted_linear_bad (g : Scale n a b R E) (p : BW n) (hp : p ≠ 0) :
    Nat.card {G : XCheckSample p a // badSparseLinearSample p R G} * 2^4 ≤
      Nat.card (XCheckSample p a) := by
  let Y (A : Rect n n) (G : XCheckSample p a) :=
    ∃ S : Rect a a, S ≠ 1 ∧ Function.Surjective (A+1).mulVec ∧
      (A+1) * (columnsToWord G).toMatrix' = (columnsToWord G).toMatrix' * S
  have hn := g.low
  have hn' : 0 < n := by omega
  apply thin_union _ Y (R+1) E hn' g.card (hn.trans g.card)
  · rintro G ⟨F,S,hf,hs,hF,hr,hc,he⟩
    refine ⟨F-1,sub_ne_zero.mpr hf,thin_sub_one F hr hc, S,hs,?_⟩
    rw [sub_add_cancel]; exact ⟨hF,he⟩
  intro u hu A hA
  let P (S : Rect a a) (G : XCheckSample p a) := S ≠ 1 ∧ Function.Surjective (A+1).mulVec ∧
    (A+1) * (columnsToWord G).toMatrix' = (columnsToWord G).toMatrix' * S
  apply scaled_union _ P (a*a) _ _ (fun _ h => h)
  · intro S
    by_cases h : S ≠ 1 ∧ Function.Surjective (A+1).mulVec
    · have he : P S = fun G => (A+1) * (columnsToWord G).toMatrix' =
          (columnsToWord G).toMatrix' * S := by funext G; simp [P,h.1,h.2]
      rw [he]
      apply planted_linear_solution_count p hp _ S hn' h.2 h.1
      rw [add_sub_cancel_right,hA.1]
      have hl := g.linear
      have hr := scale_rank_slack g hu
      omega
    · have : IsEmpty {G // P S G} := ⟨fun G => h ⟨G.property.1,G.property.2.1⟩⟩
      simp
  · rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := 𝔽),ZMod.card,dim_rect]

def plantedQFail (p : BW n) (a b R : ℕ) (z : CSSJointSample p a b) : Prop :=
  ∃ Q : Rect n n, Q.IsSymm ∧ (∀ i, wordWeight (Q.row i) ≤ R+1) ∧
    plantedRestriction Q p ≠ 0 ∧ jointSymmetricBad p a b Q z

theorem planted_symmetric_bad (g : Scale n a b R E) (p : BW n) :
    Nat.card {z // plantedQFail p a b R z} * 2^4 ≤ Nat.card (CSSJointSample p a b) := by
  let Y (Q : Rect n n) (z : CSSJointSample p a b) :=
    plantedRestriction Q p ≠ 0 ∧ jointSymmetricBad p a b Q z
  have hn := g.low
  apply thin_union _ Y (R+1) E (by omega) g.card (hn.trans g.card)
  · rintro z ⟨Q,hs,hw,hq,hbad⟩
    have hne : Q ≠ 0 := by
      rintro rfl
      apply hq
      ext v i
      change ((0 : Rect n n) *ᵥ v.val) i = 0
      simp
    refine ⟨Q,hne,⟨rfl,hw,?_⟩,hq,hbad⟩
    intro i
    change wordWeight (Qᵀ.row i) ≤ _
    rw [show Qᵀ = Q from hs]
    exact hw i
  intro u hu Q hQ
  by_cases h : plantedRestriction Q p ≠ 0
  · have hr : 0 < plantedRank Q p := by
      by_contra! hz
      exact h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)))
    have h2 := rank_le_plantedRank_add_one Q p
    have hsl := scale_rank_slack g hu
    have hr2 : u*a ≤ 2*(plantedRank Q p*a) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right a (hQ.1 ▸ (by omega : Q.rank ≤ 2*plantedRank Q p))
    have he : Y Q = jointSymmetricBad p a b Q := by funext z; simp [Y,h]
    rw [he]
    apply Nat.le_of_mul_le_mul_right _ (by decide : (0:ℕ) < 2)
    rw [Nat.mul_assoc,← pow_succ,mul_comm (Nat.card (CSSJointSample p a b)) 2]
    have hdim := g.dim
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)).trans
      (card_jointSymmetricBad_rank_le p a b Q (by omega) g.codim)
    omega
  · have : IsEmpty {z // Y Q z} := ⟨fun z => h z.property.1⟩
    simp

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
