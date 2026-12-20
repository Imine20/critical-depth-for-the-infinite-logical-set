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


/-! A rank-u matrix is determined by u indexed rows and u indexed columns.
This permits a union bound over rank, independent of the number of changed rows. -/

theorem rank_indices (v : Fin n → BW n) (u : ℕ)
    (hu : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range v)) = u) :
    ∃ r : Fin u → Fin n, Submodule.span 𝔽 (Set.range (v ∘ r)) =
      Submodule.span 𝔽 (Set.range v) := by
  classical
  obtain ⟨S, _, _, hsp, hind⟩ := exists_linearIndepOn_extension
    (K := 𝔽) (v := v) (s := (∅ : Set (Fin n))) (t := Set.univ)
    (linearIndepOn_empty 𝔽 v) (Set.empty_subset _)
  have he : Set.range (fun i : S => v i.val) = v '' S := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨_,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hspan : Submodule.span 𝔽 (Set.range (fun i : S => v i.val)) =
      Submodule.span 𝔽 (Set.range v) := by
    rw [he,show Set.range v = v '' (Set.univ : Set (Fin n)) by simp]
    exact le_antisymm (Submodule.span_mono (Set.image_mono (Set.subset_univ S)))
      (Submodule.span_le.mpr hsp)
  have hc : Fintype.card S = u := by
    rw [← hu, ← hspan,finrank_span_eq_card hind]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val,?_⟩
  change Submodule.span 𝔽 (Set.range ((fun i : S => v i.val) ∘ e)) = _
  rwa [e.surjective.range_comp]

theorem sparse_rank_recover {u : ℕ} (A B : Matrix (Fin n) (Fin n) 𝔽)
    (r : Fin u → Fin n) (hr : Submodule.span 𝔽 (Set.range (A.row ∘ r)) =
      Submodule.span 𝔽 (Set.range A.row))
    (hc : Submodule.span 𝔽 (Set.range A.col) = Submodule.span 𝔽 (Set.range B.col))
    (he : ∀ i, A.row (r i) = B.row (r i)) : A = B := by
  ext i j
  have h : A.col j - B.col j ∈ A.mulVecLin.range := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨j,rfl⟩
    · rw [hc]
      exact Submodule.subset_span ⟨j,rfl⟩
  obtain ⟨x,hx⟩ := h
  change A *ᵥ x = A.col j - B.col j at hx
  have hker : Submodule.span 𝔽 (Set.range A.row) ≤ (bitFunctional x).ker := by
    rw [← hr]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change dotProduct x (A.row (r l)) = 0
    rw [dotProduct_comm]
    change (A *ᵥ x) (r l) = 0
    rw [hx,Pi.sub_apply]
    exact sub_eq_zero.mpr (congrFun (he l) j)
  have hv : dotProduct x (A.row i) = 0 := hker (Submodule.subset_span ⟨i,rfl⟩)
  rw [dotProduct_comm] at hv
  change (A *ᵥ x) i = 0 at hv
  rw [hx,Pi.sub_apply] at hv
  exact sub_eq_zero.mp hv

def thinRank (n w u : ℕ) (A : Matrix (Fin n) (Fin n) 𝔽) : Prop :=
  A.rank = u ∧ (∀ i, wordWeight (A.row i) ≤ w) ∧ ∀ i, wordWeight (A.col i) ≤ w

theorem thinRank_count (n w u E : ℕ) (hn : 0 < n) (hnE : n ≤ 2^E) (hw : w+1 ≤ 2^E) :
    Nat.card {A // thinRank n w u A} ≤ 2^(u*(2*E*(w+2))) := by
  classical
  let M := {A // thinRank n w u A}
  let Y := Fin n × {x : BW n // wordWeight x ≤ w}
  have hY : Nat.card Y ≤ 2^(E*(w+2)) := by
    have hB : Nat.card {x : BW n // wordWeight x ≤ w} ≤ 2^(E*(w+1)) := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      exact (card_binary_atMost_le n w).trans (natShells_le_power n w E hn hnE hw)
    rw [show Y = _ from rfl,Nat.card_prod,Nat.card_fin]
    exact (Nat.mul_le_mul hnE hB).trans_eq (by rw [← pow_add];congr 1;ring)
  choose r hr using fun A : M => rank_indices A.val.row u
    (A.val.rank_eq_finrank_span_row.symm.trans A.property.1)
  choose c hc using fun A : M => rank_indices A.val.col u
    (A.val.rank_eq_finrank_span_cols.symm.trans A.property.1)
  let encode : M → (Fin u → Y) × (Fin u → Y) := fun A =>
    (fun i => ⟨r A i,A.val.row (r A i),A.property.2.1 _⟩,
     fun i => ⟨c A i,A.val.col (c A i),A.property.2.2 _⟩)
  have hinj : Function.Injective encode := by
    intro A B h
    have hcol : A.val.col ∘ c A = B.val.col ∘ c B := by
      funext j
      exact congrArg (fun z => ((z.2 j).2).val) h
    apply Subtype.ext
    apply sparse_rank_recover A.val B.val (r A) (hr A)
    · rw [← hc A,← hc B,hcol]
    · intro i
      have hi : r A i = r B i := congrArg (fun z => (z.1 i).1) h
      exact (show A.val.row (r A i) = B.val.row (r B i) from
        congrArg (fun z => ((z.1 i).2).val) h).trans (congrArg B.val.row hi.symm)
  apply (Nat.card_le_card_of_injective encode hinj).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  have h := Nat.pow_le_pow_left hY u
  exact (Nat.mul_le_mul h h).trans_eq (by rw [← pow_mul,← pow_add];congr 1;ring)

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
