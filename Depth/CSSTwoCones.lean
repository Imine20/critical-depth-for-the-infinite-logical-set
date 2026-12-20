module

public import Depth.CSSTwoCommutant

/-!
# An input and output cone with a common coordinate

An entry between opposite parity sectors changes some bit. A translation
changes that same bit between the output labels, so the two cones share
at least one site. Even at distance 2 q^⌈h/2⌉ + 1 this leaves two planted
sites outside both cones.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces

open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
open CriticalDepth.FaultCircuitSupport CriticalDepth.FaultNativeModel
open CriticalDepth.Arithmetic Matrix

variable {n : ℕ}

variable {q h : ℕ}

theorem exists_two_cones_parity_probe (p : BW n) (hp : 0 < wordWeight p)
    (hq : 1 ≤ q) (L : Layers n q) (hl : L.length ≤ h) :
    ∃ (S T : Finset (Fin n)) (O : Operator (QubitBasis n)) (x y : BW n),
      S.card ≤ q ^ ceilHalf h ∧ T.card ≤ q ^ ceilHalf h ∧
      SupportedOn O S ∧ SupportedOn (propagate (layerSequenceEval L) O) T ∧
      dotProduct p x ≠ dotProduct p y ∧
      O ((binaryWordEquiv n).symm x) ((binaryWordEquiv n).symm y) ≠ 0 := by
  let F := L.take (ceilHalf h)
  let G := L.drop (ceilHalf h)
  let R := F.reverse.map Layer.adjoint
  let A := layerSequenceEval F
  let B := layerSequenceEval G
  have hu : IsUnitary A := layerSequenceEval_isUnitary _
  have hL : layerSequenceEval L = B * A := by
    rw [← List.take_append_drop (ceilHalf h) L, layerSequenceEval_append]
  obtain ⟨k, P, x, y, hxy, he⟩ := exists_site_probe_parity p hp A hu
  let E := pauliMatrix 0 (singleSitePauli k P)
  let O := propagate A.conjTranspose E
  have hE : SupportedOn E {k} := singleSitePauli_supportedOn {k} k (by simp) P
  have hcard (D : Layers n q) (hlen : D.length ≤ ceilHalf h) :
      (layerSequenceCone D {k}).card ≤ q ^ ceilHalf h := by
    refine le_trans ?_ (Nat.pow_le_pow_right hq hlen)
    simpa using layerSequenceCone_card_le D {k} hq
  refine ⟨layerSequenceCone R {k},layerSequenceCone G {k},O,x,y,
    hcard R ?_,hcard G ?_,?_,?_,hxy,he⟩
  · simp [R,F]
  · simp only [G,List.length_drop,ceilHalf]
    omega
  · have hR : layerSequenceEval R = A.conjTranspose := layerSequenceEval_reverse_adjoint F
    unfold O
    rw [← hR]
    exact layerSequence_conjugate_supportedOn R {k} hE
  · have hB : propagate (layerSequenceEval L) O = propagate B E := by
      rw [hL, show propagate (B * A) O = propagate B (propagate A O) by
        simp only [propagate, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
      rw [show propagate A O = E from undo_propagate A E hu]
    rw [hB]
    exact layerSequence_conjugate_supportedOn G {k} hE

theorem binary_supported_entry_agrees {S : Finset (Fin n)} {O : Operator (QubitBasis n)}
    (hs : SupportedOn O S) {x y : BW n}
    (hn : O ((binaryWordEquiv n).symm x) ((binaryWordEquiv n).symm y) ≠ 0)
    (k : Fin n) (hk : k ∉ S) : x k = y k := by
  obtain ⟨A, rfl⟩ := hs
  by_contra hne
  apply hn
  unfold localEmbed
  exact ite_eq_right fun h => hne (qubitBitEquiv.symm.injective (h k hk))

private theorem planted_site_outside (p : BW n) (S : Finset (Fin n))
    (h : S.card < wordWeight p) : ∃ i : Fin n, i ∉ S ∧ p i = 1 := by
  by_contra! hn
  apply (not_le_of_gt h)
  apply wordWeight_le_of_supported
  intro i hi
  exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ (hn i hi)

/-- Two active coordinates avoided by the input and output supports
of a probe connecting different computational basis labels. -/
theorem two_planted_sites_outside {U O : Operator (QubitBasis n)} (hu : IsUnitary U)
    {f : Equiv.Perm (BW n)} {u : BW n → ℂˣ} (hm : binaryMonomial U f u)
    (c : BW n) (hf : ∀ x, f x = x + c)
    {S T : Finset (Fin n)} (hs : SupportedOn O S) (ht : SupportedOn (propagate U O) T)
    {x y : BW n} (hxy : x ≠ y)
    (hn : O ((binaryWordEquiv n).symm x) ((binaryWordEquiv n).symm y) ≠ 0)
    (p : BW n) (hp : S.card + T.card < wordWeight p) :
    ∃ i j : Fin n, i ≠ j ∧ p i = 1 ∧ p j = 1 ∧ i ∉ S ∪ T ∧ j ∉ S ∪ T := by
  obtain ⟨k,hk⟩ : ∃ k : Fin n, x k ≠ y k := by
    by_contra! h
    exact hxy (funext h)
  have hnk : propagate U O ((binaryWordEquiv n).symm (f x))
      ((binaryWordEquiv n).symm (f y)) ≠ 0 := by
    intro hz
    have he := monomial_conjugate_entry U hu f u hm O x y
    rw [hz,zero_mul] at he
    exact (mul_ne_zero (Units.ne_zero (u x)) hn) he.symm
  have hks : k ∈ S := by
    by_contra h
    exact hk (binary_supported_entry_agrees hs hn _ h)
  have hkt : k ∈ T := by
    by_contra h
    have he := binary_supported_entry_agrees ht hnk _ h
    rw [hf,hf,Pi.add_apply,Pi.add_apply] at he
    exact hk (add_right_cancel he)
  have hpos : 0 < (S ∩ T).card := Finset.card_pos.mpr ⟨k,Finset.mem_inter.mpr ⟨hks,hkt⟩⟩
  have hc := Finset.card_union_add_card_inter S T
  obtain ⟨i,hi,hpi⟩ := planted_site_outside p (S ∪ T) (by omega)
  have hle := Finset.card_insert_le i (S ∪ T)
  obtain ⟨j,hj,hpj⟩ := planted_site_outside p (insert i (S ∪ T)) (by omega)
  exact ⟨i,j,fun h => hj (Finset.mem_insert.mpr (Or.inl h.symm)),hpi,hpj,hi,
    fun h => hj (Finset.mem_insert_of_mem h)⟩

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
