module

public import Depth.CSSRandomRigidity
public import Depth.CSSUpperSaturationFamily
public import Depth.UniformCSS

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


/-! A binary rank bound without a change of field. A new vector x with
Fx outside W + span{x} yields a whole row of free parameters in the
intertwiner image. At maximality F acts identically on the quotient. -/

abbrev Rect (n a : ℕ) := Matrix (Fin n) (Fin a) 𝔽

def intertwinerMap (F : Rect n n) (S : Rect a a) : Rect n a →ₗ[𝔽] Rect n a where
  toFun A := F * A - A * S
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' r A := by simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]

theorem intertwiner_column (F : Rect n n) (S : Rect a a) (x : BW n) (y : BW a) (j : Fin a) :
    (intertwinerMap F S (vecMulVec x y)).col j =
      y j • (F *ᵥ x) - (y ᵥ* S) j • x := by
  ext i
  simp only [intertwinerMap,LinearMap.coe_mk,AddHom.coe_mk,mul_vecMulVec,vecMulVec_mul,
    col_apply,Matrix.sub_apply,vecMulVec_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem binary_bit (a : 𝔽) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem range_intertwiner_large (F : Rect n n) (S : Rect a a)
    (hf : Function.Surjective F.mulVec) (hs : S ≠ 1) :
    n ≤ Module.finrank 𝔽 (intertwinerMap F S).range := by
  obtain ⟨i,j,hij⟩ : ∃ i j, S i j ≠ (1 : Rect a a) i j := by
    by_contra! h
    exact hs (Matrix.ext h)
  let T := intertwinerMap F S
  let e : BW a := Pi.single i 1
  let U : BW n →ₗ[𝔽] Rect n a :=
    { toFun := fun x => T (vecMulVec x e)
      map_add' := by intros; simp [add_vecMulVec]
      map_smul' := by intros; simp [smul_vecMulVec] }
  have hU : Function.Injective U := by
    intro x y he
    have h := congrArg (fun M : Rect n a => M.col j) he
    change (T (vecMulVec x e)).col j = (T (vecMulVec y e)).col j at h
    simp only [T,e,intertwiner_column,Matrix.single_one_vecMul] at h
    by_cases hji : j = i
    · subst j
      have h0 : S i i = 0 := (binary_bit _).resolve_right (by simpa using hij)
      simp [h0] at h
      exact (Finite.injective_iff_surjective.mpr hf) h
    · have h1 : S i j = 1 := (binary_bit _).resolve_left (by simpa [one_apply,Ne.symm hji] using hij)
      simpa [h1,Pi.single_eq_of_ne hji] using h
  have hle : U.range ≤ T.range := by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
  simpa [LinearMap.finrank_range_of_inj hU, BW, Module.finrank_fintype_fun_eq_card] using
    Submodule.finrank_mono hle

def columnPart (T : Rect n a →ₗ[𝔽] Rect n a) (W : Submodule 𝔽 (BW n)) :
    Submodule 𝔽 (Rect n a) where
  carrier := {A | A ∈ T.range ∧ ∀ j, A.col j ∈ W}
  zero_mem' := ⟨T.range.zero_mem,fun _ => W.zero_mem⟩
  add_mem' := fun hx hy => ⟨T.range.add_mem hx.1 hy.1,fun j => W.add_mem (hx.2 j) (hy.2 j)⟩
  smul_mem' := fun r _ hx => ⟨T.range.smul_mem r hx.1,fun j => W.smul_mem r (hx.2 j)⟩

theorem grow_columnPart (F : Rect n n) (S : Rect a a)
    (W : Submodule 𝔽 (BW n)) (x : BW n)
    (hx : F *ᵥ x ∉ W ⊔ Submodule.span 𝔽 {x}) :
    ∃ V : Submodule 𝔽 (BW n), Module.finrank 𝔽 W < Module.finrank 𝔽 V ∧
      Module.finrank 𝔽 V ≤ Module.finrank 𝔽 W + 2 ∧
      Module.finrank 𝔽 (columnPart (intertwinerMap F S) W) + a ≤
      Module.finrank 𝔽 (columnPart (intertwinerMap F S) V) := by
  classical
  let T := intertwinerMap F S
  let P := columnPart T W
  let X := Submodule.span 𝔽 ({x} : Set (BW n))
  let Y := Submodule.span 𝔽 ({F *ᵥ x} : Set (BW n))
  let V := W ⊔ X ⊔ Y
  let U : BW a →ₗ[𝔽] Rect n a :=
    { toFun := fun y => T (vecMulVec x y)
      map_add' := by intros; simp [vecMulVec_add]
      map_smul' := by intros; simp [vecMulVec_smul] }
  have hW : W ≤ V := le_sup_left.trans le_sup_left
  have hX : x ∈ X := Submodule.subset_span (Set.mem_singleton x)
  have hFx : F *ᵥ x ∈ V := (le_sup_right : Y ≤ V)
    (Submodule.subset_span (Set.mem_singleton _))
  have hker (y) (h : U y ∈ P) : y = 0 := by
    funext j
    rcases binary_bit (y j) with hz | ho
    · exact hz
    have hh : (T (vecMulVec x y)).col j ∈ W := h.2 j
    unfold T at hh
    rw [intertwiner_column,ho,one_smul] at hh
    exact False.elim (hx (Submodule.mem_sup.mpr ⟨_,hh,_,X.smul_mem ((y ᵥ* S) j) hX,
      sub_add_cancel _ _⟩))
  have hinj : Function.Injective U := by
    intro y z hyz
    exact sub_eq_zero.mp (hker (y-z) (by rw [map_sub,hyz,sub_self]; exact P.zero_mem))
  have hdim : Module.finrank 𝔽 U.range = a := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hdis : Disjoint P U.range := by
    apply Submodule.disjoint_def.mpr
    rintro _ hp ⟨y,rfl⟩
    rw [hker y hp,map_zero]
  have hle : P ⊔ U.range ≤ columnPart T V := by
    apply sup_le
    · intro A h
      exact ⟨h.1,fun j => hW (h.2 j)⟩
    · rintro _ ⟨y,rfl⟩
      refine ⟨⟨vecMulVec x y,rfl⟩,?_⟩
      intro j
      change (intertwinerMap F S (vecMulVec x y)).col j ∈ V
      rw [intertwiner_column]
      exact V.sub_mem (V.smul_mem _ hFx)
        (V.smul_mem _ ((show X ≤ V from le_sup_right.trans le_sup_left) hX))
  refine ⟨V,Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW ?_),?_,?_⟩
  · intro he
    exact hx ((le_sup_left : W ≤ W ⊔ X) (he.symm ▸ hFx))
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq W X
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ X) Y
    have h3 : Module.finrank 𝔽 X ≤ 1 := by simpa using
      (finrank_span_le_card (R := 𝔽) ({x} : Set (BW n)))
    have h4 : Module.finrank 𝔽 Y ≤ 1 := by simpa using
      (finrank_span_le_card (R := 𝔽) ({F *ᵥ x} : Set (BW n)))
    dsimp [V]; omega
  · have h := Submodule.finrank_sup_add_finrank_inf_eq P U.range
    rw [hdis.eq_bot,finrank_bot,add_zero,hdim] at h
    exact h.ge.trans (Submodule.finrank_mono hle)

theorem rank_intertwiner (F : Rect n n) (S : Rect a a) (hf : Function.Surjective F.mulVec) :
    (F-1).rank * a ≤ 2 * Module.finrank 𝔽 (intertwinerMap F S).range := by
  classical
  let T := intertwinerMap F S
  let _ : Finite (Submodule 𝔽 (BW n)) :=
    Finite.of_injective (fun W => (W : Set (BW n))) SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule 𝔽 (BW n))
  let A := Finset.univ.filter fun W : Submodule 𝔽 (BW n) =>
    Module.finrank 𝔽 W * a ≤ 2 * Module.finrank 𝔽 (columnPart T W)
  have hA : A.Nonempty := ⟨⊥,by simp [A]⟩
  obtain ⟨W,hW,hmax⟩ := Finset.exists_max_image A (fun W => Module.finrank 𝔽 W) hA
  have hw := (Finset.mem_filter.mp hW).2
  have hstep (x : BW n) : F *ᵥ x ∈ W ⊔ Submodule.span 𝔽 {x} := by
    by_contra hx
    obtain ⟨V,hlt,hv,hp⟩ := grow_columnPart F S W x hx
    apply (not_le_of_gt hlt) (hmax V (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩))
    have hmul := Nat.mul_le_mul_right a hv
    rw [add_mul] at hmul
    unfold T at *
    omega
  have hstable (x : BW n) (hx : x ∈ W) : F *ᵥ x ∈ W := by
    exact (sup_le le_rfl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) (hstep x)
  let f : W → W := fun x => ⟨F *ᵥ x.val, hstable x.val x.property⟩
  have fi : Function.Injective F.mulVec := Finite.injective_iff_surjective.mpr hf
  have fs : Function.Surjective f := Finite.surjective_of_injective
    (fun x y he => Subtype.ext (fi (congrArg Subtype.val he)))
  have hsub : (F-1).mulVecLin.range ≤ W := by
    rintro _ ⟨x,rfl⟩
    change (F - 1) *ᵥ x ∈ W
    rw [Matrix.sub_mulVec,one_mulVec]
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (hstep x)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases binary_bit c with hc | hc
    · rw [hc,zero_smul,add_zero] at he
      obtain ⟨v,hv⟩ := fs ⟨_,he ▸ hy⟩
      have hxx : v.val = x := fi (congrArg Subtype.val hv)
      exact W.sub_mem (he ▸ hy) (hxx ▸ v.property)
    · rw [hc,one_smul] at he
      rw [← he,add_sub_cancel_right]
      exact hy
  exact (Nat.mul_le_mul_right a (Submodule.finrank_mono hsub)).trans
    (hw.trans (Nat.mul_le_mul_left 2 (Submodule.finrank_mono (show columnPart T W ≤ T.range from
      fun _ h => h.1))))

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
