module

public import Depth.NewCSSDist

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

structure PlantedChecks {n : ℕ} (H J : Submodule CSSBit (CSSWord n)) (p : BW n) (R : ℕ) : Prop where
  compatible : H ≤ cssOrthogonal J
  xDimension : 1 ≤ Module.finrank CSSBit H
  nontrivialLogical : Module.finrank CSSBit H + Module.finrank CSSBit J < n
  planted : p ∈ cssOrthogonal H
  short : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R+1 → v = 0 ∨ v = p
  zDualDistance : ∀ v ∈ cssOrthogonal J, v ≠ 0 →
    R * (Module.finrank CSSBit H + 1) < wordWeight v
  zDistance : ∀ v ∈ J, v ≠ 0 →
    max (R * (Module.finrank CSSBit H + 1))
      ((Module.finrank CSSBit J + 1) * (R + 1) + R) < wordWeight v
  linearFix : ∀ F : Matrix (Fin n) (Fin n) CSSBit,
    SparseLinearPreserver H R F → ∀ x ∈ H, F *ᵥ x = x
  symmetricKill : ∀ Q : Matrix (Fin n) (Fin n) CSSBit,
    Q.IsSymm → (∀ i, wordWeight (fun j => Q i j) ≤ R + 1) →
      (∀ a ∈ H, Q *ᵥ a ∈ J) → ∀ x ∈ H, Q *ᵥ x = 0


theorem exists_planted_checks (g : Scale n a b R E)
    (p : BW n) (hp : p ≠ 0) (hpw : wordWeight p ≤ R+1) :
    ∃ H J : Submodule CSSBit (BW n), PlantedChecks H J p R ∧
      Module.finrank CSSBit H = a ∧ Module.finrank CSSBit J = b := by
  classical
  let W := R * (a+1)
  let T := newCut a b R
  let X := XCheckSample p a
  let Z := CSSJointSample p a b
  let xBad (G : X) := badXCheckSample p (R+1) W G ∨ badSparseLinearSample p R G
  let zBad (H : Submodule CSSBit (BW n)) (D : Fin b → cssOrthogonal H) :=
    (∀ x ∈ H, x ≠ 0 → W < wordWeight x) ∧ badZCheckSample H T W D
  let qBad := plantedQFail p a b R
  have hxD := plantX_count g p hp
  have hxL := planted_linear_bad g p hp
  have hx : Nat.card {G : X // xBad G} * 2^3 ≤ Nat.card X := by
    have hunion : Nat.card {G : X // xBad G} ≤
        Nat.card {G : X // badXCheckSample p (R+1) W G} +
          Nat.card {G : X // badSparseLinearSample p R G} := by
      let : Fintype X := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
      have he : (Finset.univ.filter xBad) =
          (Finset.univ.filter fun G : X => badXCheckSample p (R+1) W G) ∪
            (Finset.univ.filter fun G : X => badSparseLinearSample p R G) := by
        ext G
        simp [xBad, W]
      rw [he]
      exact Finset.card_union_le _ _
    change Nat.card {G : X // badXCheckSample p (R+1) W G} * 16 ≤ Nat.card X at hxD
    change Nat.card {G : X // badSparseLinearSample p R G} * 16 ≤ Nat.card X at hxL
    simp only [show (2:ℕ)^3=8 by decide]
    omega
  have hxc := card_joint_x_bad_le p a b xBad (2^3) hx
  have hzc : Nat.card {z : Z // jointConditionalEvent p a b zBad z} * 2 ^ 4 ≤ Nat.card Z := by
    have h := card_joint_conditional_le p a b zBad (2 ^ 4) 1 (by
      intro G H hr
      by_cases hH : ∀ x ∈ H, x ≠ 0 → W < wordWeight x
      · let P := fun D : Fin b → cssOrthogonal H => badZCheckSample H T W D
        have he : Nat.card {D : Fin b → cssOrthogonal H // zBad H D} =
            Nat.card {D : Fin b → cssOrthogonal H // P D} := by
          apply Nat.card_congr (Equiv.subtypeEquivRight _)
          intro D
          exact ⟨And.right, fun hd => ⟨hH, hd⟩⟩
        rw [he, one_mul, ← zSample_card_eq_coefficients H hr b]
        exact plantZ_count g H hr hH
      · let : IsEmpty {D : Fin b → cssOrthogonal H // zBad H D} :=
          ⟨fun D => hH D.property.1⟩
        simp)
    simpa only [one_mul] using h
  have hqc := planted_symmetric_bad g p
  have hgood (G : X) (hG : ¬ xBad G) : ¬ badXCheckSample p (wordWeight p) W G := by
    rintro (hh | ⟨v,hv,hv0,hvp,hvm⟩)
    · exact hG (.inl (.inl hh))
    · exact hG (.inl (.inr ⟨v,hv.trans hpw,hv0,hvp,hvm⟩))
  have hfull (G : X) (hG : ¬ xBad G) :
      Module.finrank CSSBit (columnsToWord G).range = a :=
    (good_xChecks_of_not_bad p rfl G (hgood G hG)).2.1
  let : Nonempty Z := ⟨(0,0)⟩
  have hpos : 0 < Nat.card Z := Nat.card_pos
  obtain ⟨G,D,hH,hX,hZ,hQ⟩ := exists_good_CSSJointSample p a b xBad zBad qBad hfull
    (by dsimp only [qBad,Z] at hpos hzc ⊢; simp only [show (2:ℕ)^3=8 by decide,show (2:ℕ)^4=16 by decide] at hxc hzc hqc; omega)
  let H := (columnsToWord G).range
  let J := (zColumnsToWord H (zSampleEquiv H hH b D)).range
  obtain ⟨hinj, _, hPH, hA, _⟩ :=
    good_xChecks_of_not_bad p rfl G (hgood G hX)
  obtain ⟨hJ, hJH, hPrimal, hDualJ⟩ :=
    good_zChecks_of_not_bad H T W (zSampleEquiv H hH b D) (fun h => hZ ⟨hA, h⟩)
  have hCompat : H ≤ cssOrthogonal J := cssChecksCompatible_symm.mpr hJH
  refine ⟨H,J,⟨hCompat,?_,?_,hPH,?_,?_,?_,?_,?_⟩,hH,hJ⟩
  · rw [hH]; have := g.x; omega
  · rw [hH,hJ]; exact g.dim
  · intro v hv hw
    by_contra! hh
    exact hX (.inl (.inr ⟨v,hw,hh.1,hh.2,hv⟩))
  · rw [hH]; exact hDualJ
  · rw [hH,hJ]; exact hPrimal
  · intro F hF x hx'
    by_cases hf : F = 1
    · rw [hf,one_mulVec]
    obtain ⟨S,hS⟩ := exists_intertwiner_of_range_preservation F (columnsToWord G) hinj hF.2.2.2.le
    have hs : S = 1 := by
      by_contra hs
      exact hX (.inr ⟨F,S,hf,hs,hF.1.2,hF.2.1,hF.2.2.1,hS⟩)
    rw [hs,Matrix.mul_one] at hS
    obtain ⟨u,rfl⟩ := hx'
    have hFA := congrArg (fun M : Rect n a => M *ᵥ u) hS
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec] at hFA
    exact hFA
  · intro Q hs hw hMap x hx'
    by_contra hne
    apply hQ
    refine ⟨Q,hs,hw,?_,hH,?_⟩
    · intro hh
      exact hne (LinearMap.congr_fun hh ⟨x,columnsToWord_range_le_planted G hx'⟩)
    · rintro _ ⟨v,hv,rfl⟩
      exact hMap v hv

variable {H J : Submodule CSSBit (BW n)} {p : BW n}

theorem PlantedChecks.xDistance (S : PlantedChecks H J p R) :
    ∀ v ∈ H, v ≠ 0 → R * (Module.finrank CSSBit H + 1) < wordWeight v :=
  fun v hv hn => S.zDualDistance v (S.compatible hv) hn

theorem PlantedChecks.allowedProjection (S : PlantedChecks H J p R) :
    HasProjection (cssOrthogonal J) (R * (Module.finrank CSSBit H + 1)) := by
  apply hasProjection_of_dualWeightAbove
  intro w hw hdual
  have h : w ∈ cssOrthogonal (cssOrthogonal J) :=
    (cssOrthogonal_mem (cssOrthogonal J) w).mpr hdual
  rw [cssOrthogonal_involutive] at h
  exact (le_max_left _ _).trans_lt (S.zDistance w h hw)

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
