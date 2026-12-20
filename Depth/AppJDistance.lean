module

public import Depth.AppJActions
public import Depth.FaultWindow

/-!
# The dressed distance is exactly the distance of one block
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

variable {m : ℕ}

theorem small_block (r : ℕ) (p : Pattern (area r)) (hp : (pauliSupport p).card < r+1) :
    IsScalar ((squareV r).conjTranspose * pauliMatrix 0 p * squareV r) :=
  subspace_scalar (physicalShorCode (columns := r) (0 : Fin (r+1)))
    (physicalShorCode_smallPauli_gaugeOnly _ p (by simpa using hp))

theorem small_product (hm : Odd (m+1)) (r : ℕ) (p : Pattern ((m+1)*area r))
    (hp : (pauliSupport p).card < r+1) :
    GaugeOnly (code hm r) (pauliMatrix 0 p) := by
  have hsmall (i : Fin (m+1)) :
      IsScalar ((squareV r).conjTranspose * pauliMatrix 0 (part p i) * squareV r) := by
    apply small_block
    rw [weight_sum] at hp
    exact (Finset.single_le_sum (f := fun i => (pauliSupport (part p i)).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt hp
  choose c hc using hsmall
  refine ⟨(∏ i, c i) • (1 : Operator (Gauge m)),?_⟩
  change (enc hm (squareV r)).conjTranspose * pauliMatrix 0 p * enc hm (squareV r) = _
  rw [enc_comp]
  unfold logical
  simp only [hc]
  rw [tensorEntries_smul c (fun _ => (1 : Operator B)), tensorEntries_one,
    Matrix.kronecker_smul,Matrix.one_kronecker_one]
  change (∏ i, c i) • ((1 : Operator (Fin (m+1) → B)).submatrix (label hm) (label hm)) = _
  rw [Matrix.submatrix_one_equiv]

theorem detects (hm : Odd (m+1)) (r : ℕ) : DetectsBelow (code hm r) (r+1) := by
  classical
  intro S hS O hO
  obtain ⟨A,rfl⟩ := hO
  let W : Submodule ℂ (Operator (LocalBasis (fun _ : Fin ((m+1)*area r) => 2) S)) :=
    (gaugeOnlyComplexSubmodule (code hm r)).comap (localEmbedLinearMap S)
  have hs : pauliTensorSpan S ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change GaugeOnly (code hm r) (localEmbed S (tensorPauli p))
    rw [← pauliMatrix_extendLocalPauli_eq_localEmbed S p]
    apply small_product
    have hsub : pauliSupport (extendLocalPauli S p) ⊆ S := by
      apply pauliSupport_subset_of_outside_identity
      intro i hi
      simp [extendLocalPauli,hi]
    exact (Finset.card_le_card hsub).trans_lt hS
  rw [tensorPauli_span_eq_top] at hs
  exact hs (show A ∈ (⊤ : Submodule ℂ _) by trivial)

theorem weight_xSite (r : ℕ) (a : Bit) :
    (pauliSupport (xSite r a)).card = if a = 0 then 0 else r+1 := by
  unfold xSite
  split
  · simp [pauliSupport]
  · exact fullXColumn_support_card _

theorem weight_single_X (r : ℕ) (i : Fin (m+1)) :
    (pauliSupport (X r (singleton i))).card = r+1 := by
  rw [X,weight_pack]
  rw [Finset.sum_eq_single i]
  · simp [weight_xSite,singleton]
  · intro j _ hji
    simp [weight_xSite,singleton,hji]
  · simp

theorem weight_all_X (r m : ℕ) :
    (pauliSupport (X r (fun _ : Fin (m+1) => 1))).card = (m+1)*(r+1) := by
  rw [X,weight_pack]
  simp [weight_xSite]

theorem compression_X (hm : Odd (m+1)) (r : ℕ) (a : Word m) :
    (V hm r).conjTranspose * pauliMatrix 0 (X r a) * V hm r =
      logical hm (fun i => xOp (a i)) := by
  rw [Matrix.mul_assoc,action_X,← Matrix.mul_assoc,V_iso,Matrix.one_mul]

/-- A logical column in any one block changes the protected parity. -/
theorem odd_X_nongauge (hm : Odd (m+1)) (r : ℕ) (a : Word m) (ha : parity a = 1) :
    ¬ GaugeOnly (code hm r) (pauliMatrix 0 (X r a)) := by
  let g : Gauge m := 0
  obtain ⟨⟨b,h⟩,he⟩ := (bits_bijective hm).2 (bits (0,g) + a)
  have hb : b = 1 := by
    apply qubitBitEquiv.injective
    have hp := congrArg parity he
    rw [parity_bits hm,parity_add,parity_bits hm,ha] at hp
    exact hp.trans (by decide : qubitBitEquiv 0 + 1 = qubitBitEquiv 1)
  subst b
  rintro ⟨A,hA⟩
  change (V hm r).conjTranspose * pauliMatrix 0 (X r a) * V hm r =
    (1 : Operator (Fin 2)) ⊗ₖ A at hA
  rw [compression_X] at hA
  have e := congrFun (congrFun hA (1,h)) (0,g)
  rw [logical_X_entry,ite_eq_left he,Matrix.kronecker_apply,Matrix.one_apply_ne
    (by decide : (1 : Fin 2) ≠ 0),zero_mul] at e
  exact one_ne_zero e

theorem actual_distance (hm : Odd (m+1)) (r : ℕ) :
    HasActualDistance (code hm r) (r+1) := by
  let i : Fin (m+1) := 0
  let p := X r (singleton i)
  exact ⟨detects hm r,pauliSupport p,weight_single_X r i,pauliMatrix 0 p,
    pauliMatrix_supportedOn_pauliSupport p,odd_X_nongauge hm r _ (parity_singleton i)⟩

end CriticalDepth.AppendixJ
