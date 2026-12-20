module

public import Depth.AppKPair

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# The two Shor arrays and their common Pauli representatives

Here m+1 is the large distance and l+1 is the smaller one. Both arrays
have m+1 rows. The second array uses the first l+1 columns. The remaining
columns in its branch are in the zero state.
-/

open FaultShorSaturation

variable {n m l : ℕ}

abbrev Grid (m l : ℕ) := Fin ((m+1) * (l+1))
abbrev address (m l : ℕ) := shorSiteEquiv (m+1) (l+1)

def leftBlock (hl : l ≤ m) : Grid m l ↪ Grid m m :=
  (address m l).toEmbedding.trans (((Function.Embedding.refl _).prodMap
    (Fin.castLEEmb (Nat.succ_le_succ hl))).trans (address m m).symm.toEmbedding)

theorem leftBlock_address (hl : l ≤ m) (u : Grid m l) :
    address m m (leftBlock hl u) =
      ((address m l u).1,Fin.castLE (Nat.succ_le_succ hl) (address m l u).2) := by
  apply Equiv.apply_symm_apply

def xWord (m l : ℕ) : Grid m l → SinglePauli :=
  physicalXWord (fullXColumn (rows := m+1) (0 : Fin (l+1)))

def zWord (m l : ℕ) : Grid m l → SinglePauli :=
  physicalZWord (fullZRow (columns := l+1) (0 : Fin (m+1)))

theorem xWord_entry (u : Grid m l) :
    xWord m l u = if (address m l u).2 = 0 then .X else .I := by
  by_cases he : (address m l u).2 = 0 <;>
    simp only [xWord,physicalXWord,fullXColumn,address] at * <;> simp [he]

theorem zWord_entry (u : Grid m l) :
    zWord m l u = if (address m l u).1 = 0 then .Z else .I := by
  by_cases he : (address m l u).1 = 0 <;>
    simp only [zWord,physicalZWord,fullZRow,repeatRows,Pi.single_apply,address] at * <;> simp [he]

theorem restrictX (hl : l ≤ m) : xWord m m ∘ leftBlock hl = xWord m l := by
  funext u
  have he : Fin.castLE (Nat.succ_le_succ hl) (address m l u).2 = 0 ↔ (address m l u).2 = 0 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    rfl
  simp only [Function.comp_apply,xWord_entry,leftBlock_address,he]

theorem restrictZ (hl : l ≤ m) : zWord m m ∘ leftBlock hl = zWord m l := by
  funext u
  simp only [Function.comp_apply,zWord_entry,leftBlock_address]

theorem xWord_off (hl : l ≤ m) (u : Grid m m) (hu : u ∉ sites (leftBlock hl)) :
    xWord m m u = .I := by
  rw [xWord_entry,ite_eq_right]
  intro he
  apply hu
  apply (mem_sites _ _).mpr
  refine ⟨(address m l).symm ((address m m u).1,0),?_⟩
  apply (address m m).injective
  rw [leftBlock_address,Equiv.apply_symm_apply]
  exact Prod.ext rfl ((show Fin.castLE (Nat.succ_le_succ hl) (0 : Fin (l+1)) = 0 by rfl).trans he.symm)

theorem zWord_weight : (pauliSupport (zWord m l)).card ≤ l+1 := by
  let f : Fin (l+1) → Grid m l := fun j => (address m l).symm (0,j)
  have hs : pauliSupport (zWord m l) ⊆ Finset.univ.image f := by
    intro u hu
    have h0 : (address m l u).1 = 0 := by
      by_contra h
      exact (Finset.mem_filter.mp hu).2 (by simp [zWord_entry,h])
    apply Finset.mem_image.mpr
    refine ⟨(address m l u).2, Finset.mem_univ _, ?_⟩
    unfold f
    rw [← h0,Prod.mk.eta,Equiv.symm_apply_apply]
  exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans (by simp)

def gridCode (m l : ℕ) : QCode ((m+1)*(l+1)) :=
  physicalShorCode (columns := l) (0 : Fin (m+1))

theorem gridX (m l : ℕ) :
    pauliMatrix 0 (xWord m l) * (gridCode m l).encoding =
      (gridCode m l).encoding * (SinglePauli.X.matrix ⊗ₖ (1 : Operator (Fin 1))) :=
  physicalShorEncoding_fullXColumn 0

theorem gridZ (m l : ℕ) :
    pauliMatrix 0 (zWord m l) * (gridCode m l).encoding =
      (gridCode m l).encoding * (SinglePauli.Z.matrix ⊗ₖ (1 : Operator (Fin 1))) := by
  have he : Matrix.diagonal logicalZ = SinglePauli.Z.matrix ⊗ₖ (1 : Operator (Fin 1)) := by
    ext ⟨i,j⟩ ⟨k,u⟩
    fin_cases j; fin_cases u
    fin_cases i <;> fin_cases k <;>
      norm_num [logicalZ,shorLogicalEquiv,qubitBitEquiv,diagonal_apply,kronecker_apply,
        Matrix.one_apply, SinglePauli.matrix]
  rw [← he]
  exact physicalShorEncoding_fullZRow 0

variable (f : Grid m m ↪ Fin n) (hl : l ≤ m)

def markerString : QubitBasis n := fun i => if i ∈ sites f then 0 else 1

def arrays (ht : (sites f)ᶜ.Nonempty) : Branches n where
  A := padCode f (fun _ => 0) (gridCode m m)
  B := padCode ((leftBlock hl).trans f) (markerString f) (gridCode m l)
  T := (sites f)ᶜ
  ha := pad_sector f _ _ (fun _ hi => Finset.mem_compl.mp hi) (fun _ _ => rfl)
  hb := pad_sector _ _ _ (by
    intro i hi hn
    obtain ⟨j,rfl⟩ := (mem_sites _ _).mp hn
    exact Finset.mem_compl.mp hi ((mem_sites _ _).mpr ⟨_,rfl⟩))
    (fun i hi => by simp [markerString,Finset.mem_compl.mp hi])
  ht := ht

theorem grid_distance (ht : (sites f)ᶜ.Nonempty) :
    HasActualDistance (arrays f hl ht).A (m+1) ∧ HasActualDistance (arrays f hl ht).B (l+1) := by
  exact ⟨pad_actual _ _ _ (physicalShorCode_hasActualDistance 0 le_rfl),
    pad_actual _ _ _ (physicalShorCode_hasActualDistance 0 (Nat.succ_le_succ hl))⟩

theorem arrays_X (ht : (sites f)ᶜ.Nonempty) :
    pauliMatrix 0 (liftWord f (xWord m m)) * (arrays f hl ht).code.encoding =
    (arrays f hl ht).code.encoding * (SinglePauli.X.matrix ⊗ₖ (1 : Operator (Fin 1))) := by
  apply Branches.acts_together
  · exact lift_action _ _ _ _ _ (gridX m m)
  · refine lifted_action ((leftBlock hl).trans f) (markerString f) (gridCode m l)
      _ _ _ ?_ ?_ (gridX m l)
    · intro i hi
      left
      by_cases hu : i ∈ sites f
      · obtain ⟨u,rfl⟩ := (mem_sites _ _).mp hu
        rw [lift_at]
        apply xWord_off hl
        intro hx
        obtain ⟨j,rfl⟩ := (mem_sites _ _).mp hx
        exact hi ((mem_sites _ _).mpr ⟨j,rfl⟩)
      · exact lift_off _ _ hu
    · funext i
      exact (lift_at f (xWord m m) _).trans (congrFun (restrictX hl) i)

theorem arrays_Z (ht : (sites f)ᶜ.Nonempty) :
    pauliMatrix 0 (liftWord f (zWord m m)) * (arrays f hl ht).code.encoding =
    (arrays f hl ht).code.encoding * (SinglePauli.Z.matrix ⊗ₖ (1 : Operator (Fin 1))) := by
  apply Branches.acts_together
  · exact lift_action _ _ _ _ _ (gridZ m m)
  · refine lifted_action ((leftBlock hl).trans f) (markerString f) (gridCode m l)
      _ _ _ ?_ ?_ (gridZ m l)
    · intro i _
      by_cases hu : i ∈ sites f
      · obtain ⟨u,rfl⟩ := (mem_sites _ _).mp hu
        rw [lift_at,zWord_entry]
        split
        · exact Or.inr ⟨rfl,ite_eq_left ((mem_sites _ _).mpr ⟨u,rfl⟩)⟩
        · exact Or.inl rfl
      · exact Or.inl (lift_off _ _ hu)
    · funext i
      exact (lift_at f (zWord m m) _).trans (congrFun (restrictZ hl) i)

end CriticalDepth.Delayed
