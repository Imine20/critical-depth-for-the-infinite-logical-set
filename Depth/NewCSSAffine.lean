module

public import Depth.NewCSSParity

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


private theorem dotProduct_eq_on_rows {v x y : BinaryWord (Fin n)}
    (hxy : ∀ i, v i ≠ 0 → x i = y i) : dotProduct v x = dotProduct v y := by
  classical
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · rw [hxy i hi]

/-- The classical binary permutation is affine whenever the coordinate
locality and the source CSS coset and distance constraints hold. -/
theorem planted_affine_of_coset_preservation
    (H L : Submodule (ZMod 2) (BinaryWord (Fin n))) (R D : ℕ) (hD : 2 ≤ D)
    (T : ShortOrthogonalityTests H D)
    (p : BW n) (hp : p ≠ 0)
    (hshort : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R+1 → v = 0 ∨ v = p) (hL : HasProjection L (R * D))
    (hWeight : ∀ w ∈ H, wordWeight w ≤ R * D → w = 0)
    (f : BinaryWord (Fin n) → BinaryWord (Fin n)) (hBij : Function.Bijective f)
    (rows cols : (Fin n) → Finset (Fin n)) (hrows : ∀ i, (rows i).card ≤ R)
    (hcols : ∀ j, (cols j).card ≤ R)
    (hLocal : ∀ i, DependsOn (rows i) (fun x => f x i))
    (hFlip : ∀ j x i, i ∉ cols j → bitDifference f j x i = 0)
    (hCoset : ∀ a ∈ H, ∀ x ∈ L, f (x + a) + f x ∈ H) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2), SparseLinearPreserver H R A ∧
      ∀ x, f x = A *ᵥ x + f 0 := by
  classical
  have hglobal (a : BinaryWord (Fin n)) (ha : a ∈ H) (x : BinaryWord (Fin n)) :
      f (x + a) + f x ∈ H := by
    apply (T.characterize _).mpr
    intro v hv
    let supp := Finset.univ.filter fun i => v i ≠ 0
    let S := supp.biUnion rows
    have hsupp : supp.card = wordWeight v := by
      unfold supp wordWeight
      congr 1
      ext i
      simp only [Finset.mem_filter]
    have hS : S.card ≤ R * D := by
      calc
        S.card ≤ ∑ i ∈ supp, (rows i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ supp, R := Finset.sum_le_sum fun i _ => hrows i
        _ = R * supp.card := by simp [Nat.mul_comm]
        _ ≤ R * D := Nat.mul_le_mul_left R (hsupp ▸ T.weight_le v hv)
    let test : BinaryWord (Fin n) → ZMod 2 := fun y => dotProduct v (f (y + a) + f y)
    have hdep : DependsOn S test := by
      intro y z hyz
      apply dotProduct_eq_on_rows
      intro i hi
      have hrow : ∀ j ∈ rows i, y j = z j := fun j hj =>
        hyz j (Finset.mem_biUnion.mpr ⟨i, by simp [supp, hi], hj⟩)
      have h1 : f (y + a) i = f (z + a) i :=
        hLocal i _ _ (fun j hj => by simp only [Pi.add_apply, hrow j hj])
      exact congrArg₂ (· + ·) h1 (hLocal i y z hrow)
    exact eq_zero_of_dependence_and_projection hL hS hdep
      (fun y hy => (T.characterize _).mp (hCoset a ha y hy) v hv) x
  have hinv (j : (Fin n)) (a : BinaryWord (Fin n)) (ha : a ∈ H) (x : BinaryWord (Fin n)) :
      bitDifference f j (x + a) = bitDifference f j x := by
    have hmem : bitDifference f j (x + a) + bitDifference f j x ∈ H := by
      have h1 := H.add_mem (hglobal a ha (x + Pi.single j 1)) (hglobal a ha x)
      have hswap : x + a + Pi.single j 1 = x + Pi.single j 1 + a := by abel
      simp only [bitDifference, hswap]
      convert h1 using 1; abel
    have hsmall : wordWeight (bitDifference f j (x + a) + bitDifference f j x) ≤ R := by
      refine (wordWeight_le_of_supported (S := cols j) ?_).trans (hcols j)
      intro i hi
      simp [hFlip j (x + a) i hi, hFlip j x i hi]
    have hRD : R ≤ R * D := by
      calc
        R = R * 1 := (Nat.mul_one R).symm
        _ ≤ R * D := Nat.mul_le_mul_left R (by omega)
    have hzero := hWeight _ hmem (hsmall.trans hRD)
    exact sub_eq_zero.mp (by rwa [ZModModule.sub_eq_add])
  have hpar (j : Fin n) : ParityOnly p (bitDifference f j) := by
    intro x y hxy
    funext i
    refine parity_only_of_local hshort (hrows i)
      (f := fun y => bitDifference f j y i) ?_ ?_ x y hxy
    · intro y z hyz
      have h1 : f (y + Pi.single j 1) i = f (z + Pi.single j 1) i :=
        hLocal i _ _ (fun l hl => by simp only [Pi.add_apply, hyz l hl])
      exact congrArg₂ (· + ·) h1 (hLocal i y z hyz)
    · intro a ha y
      exact congrFun (hinv j a ha y) i
  have hconst := bit_diff_constant hp f hpar
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => bitDifference f j 0 i
  have hAffine : ∀ x, f x = A *ᵥ x + f 0 := affine_of_constant_bitDifferences f hconst
  refine ⟨A, ⟨?_, ?_, ?_, ?_⟩, hAffine⟩
  · apply Finite.injective_iff_bijective.mp
    intro x y hxy
    apply hBij.1
    rw [hAffine x, hAffine y, hxy]
  · intro i
    refine (wordWeight_le_of_supported (S := rows i) ?_).trans (hrows i)
    intro j hj
    have hsame : ∀ l ∈ rows i, (Pi.single j (1 : ZMod 2) : BinaryWord (Fin n)) l = (0 : BinaryWord (Fin n)) l := by
      intro l hl
      have hne : l ≠ j := fun h => hj (h ▸ hl)
      exact Pi.single_eq_of_ne hne _
    have hval := hLocal i (Pi.single j 1) 0 hsame
    change (f (0 + Pi.single j 1) + f 0) i = 0
    simp [hval, ZModModule.add_self]
  · intro j
    exact (wordWeight_le_of_supported (S := cols j) (fun i hi => hFlip j 0 i hi)).trans (hcols j)
  · have hAH (x : BinaryWord (Fin n)) (hx : x ∈ H) : A *ᵥ x ∈ H := by
      have hh := hglobal x hx 0
      rw [zero_add, hAffine x, add_assoc, ZModModule.add_self, add_zero] at hh
      exact hh
    let F : H → H := fun x => ⟨A *ᵥ x.val, hAH x.val x.property⟩
    have hF : Function.Surjective F := Finite.surjective_of_injective (by
      intro x y hxy
      apply Subtype.ext
      apply hBij.1
      have hxy' : A *ᵥ x.val = A *ᵥ y.val := congrArg Subtype.val hxy
      rw [hAffine x.val, hAffine y.val, hxy'])
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hAH y hy
    · intro hx
      obtain ⟨y, hy⟩ := hF ⟨x, hx⟩
      exact ⟨y.val, y.property, congrArg Subtype.val hy⟩

variable {H J : Submodule CSSBit (BW n)} {p : BW n} {R : ℕ}

theorem PlantedChecks.weight_gap (S : PlantedChecks H J p R) (hR : 1 ≤ R) :
    R+1 ≤ R*(Module.finrank CSSBit H+1) := by
  have h := Nat.mul_le_mul_left R (S.xDimension)
  rw [Nat.mul_one] at h
  exact (Nat.add_le_add h hR).trans_eq (by ring)

theorem PlantedChecks.not_check (S : PlantedChecks H J p R) (hR : 1 ≤ R) (hp : p ≠ 0)
    (hw : wordWeight p ≤ R+1) : p ∉ J := by
  intro hm
  exact (not_lt_of_ge (hw.trans ((S.weight_gap hR).trans (le_max_left _ _)))) (S.zDistance p hm hp)

theorem PlantedChecks.linear_id (S : PlantedChecks H J p R) (hR : 1 ≤ R) (hp : p ≠ 0)
    (hw : wordWeight p ≤ R+1) (F : Rect n n) (hF : SparseLinearPreserver H R F)
    (hL : ∀ x ∈ cssOrthogonal J, F *ᵥ x ∈ cssOrthogonal J) : F = 1 := by
  obtain ⟨x,hx,he⟩ := exists_orthogonal_dot_one J p (S.not_check hR hp hw)
  rw [dotProduct_comm] at he
  obtain ⟨i,hi⟩ := planted_nonzero_bit hp
  have ht := thin_sub_one F hF.2.1 hF.2.2.1
  let A := F-1
  have rows (j : Fin n) : A.row j = 0 ∨ A.row j = p := by
    refine S.short _ ?_ (ht.2.1 j)
    intro v hv
    change ((F - 1) *ᵥ v) j = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, S.linearFix F hF v hv, sub_self]
    rfl
  have hcol : A *ᵥ x = A.col i := by
    funext j
    change dotProduct (A.row j) x = A.row j i
    rcases rows j with hz | hz
    · rw [hz,zero_dotProduct]; rfl
    · rw [hz,he,hi]
  have hz : A *ᵥ x = 0 := by
    by_contra hn
    have hm : A *ᵥ x ∈ cssOrthogonal J := by
      rw [show A = F-1 from rfl,Matrix.sub_mulVec,Matrix.one_mulVec]
      exact (cssOrthogonal J).sub_mem (hL x hx) hx
    have hdist := S.zDualDistance _ hm hn
    rw [hcol] at hdist
    exact (not_lt_of_ge ((ht.2.2 i).trans (S.weight_gap hR))) hdist
  apply sub_eq_zero.mp
  ext j k
  rcases rows j with h | h
  · exact congrFun h k
  · have hh : dotProduct (A.row j) x = 0 := congrFun hz j
    rw [h,he] at hh
    exact (one_ne_zero hh).elim

open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
theorem planted_allowed_preserved
    (H J : Submodule CSSBit (BW n)) (hHJ : H ≤ cssOrthogonal J)
    {U : Operator (QubitBasis n)} {f : Equiv.Perm (BW n)}
    {u : BW n → ℂˣ} (hm : binaryMonomial U f u)
    {W : Operator (Fin (2 ^ cssLogicalQubits H J))}
    (hU : Implements (physicalCSSCode H J hHJ) U W) :
    ∀ x ∈ cssOrthogonal J, f x ∈ cssOrthogonal J := by
  classical
  let v : BW n → ℂ := fun y => if y ∈ cssOrthogonal J then 1 else 0
  have hv : v ∈ cssBinarySpace H J := by
    constructor
    · intro a ha y
      have he : y+a ∈ cssOrthogonal J ↔ y ∈ cssOrthogonal J := by
        constructor
        · intro h
          simpa using (cssOrthogonal J).sub_mem h (hHJ ha)
        · intro h
          exact (cssOrthogonal J).add_mem h (hHJ ha)
      simp [v,he]
    · intro y hy
      simp [v,hy]
  intro x hx
  by_contra hn
  have h0 := (cssBinaryAction_mem_space H J hHJ U W hU v hv).2 (f x) hn
  unfold cssBinaryAction at h0
  rw [Function.comp_apply, binaryMonomial_apply_mulVec hm] at h0
  simp [v,hx] at h0

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
