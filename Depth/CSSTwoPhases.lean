module

public import Depth.CSSTwoCones

/-!
# First and mixed phase differences across a planted parity

For a translation with phases, a matrix entry of a conjugated operator
contains a ratio of the phases of the two input words. Simultaneous flips
outside the two light cones preserve both entries, hence also that ratio.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces

open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
open CriticalDepth.FaultCircuitSupport CriticalDepth.FaultNativeModel
open CriticalDepth.Arithmetic Matrix

variable {n : ℕ}

private theorem binary_supported_entry_shift {S : Finset (Fin n)}
    {O : Operator (QubitBasis n)} (hs : SupportedOn O S)
    (i : Fin n) (hi : i ∉ S) (x y : BW n) :
    O ((binaryWordEquiv n).symm (x + coordinateWord i))
      ((binaryWordEquiv n).symm (y + coordinateWord i)) =
    O ((binaryWordEquiv n).symm x) ((binaryWordEquiv n).symm y) := by
  obtain ⟨A,rfl⟩ := hs
  let e := binaryWordEquiv n
  let t : BW n := coordinateWord i
  have hinside (v : BW n) : (fun j : S => e.symm (v + t) j.val) =
      fun j : S => e.symm v j.val := by
    funext j
    apply congrArg qubitBitEquiv.symm
    have hji : j.val ≠ i := fun h => hi (h ▸ j.property)
    change v j.val + t j.val = v j.val
    rw [show t j.val = 0 from Pi.single_eq_of_ne hji _, add_zero]
  have hout (j : Fin n) : e.symm (x + t) j = e.symm (y + t) j ↔ e.symm x j = e.symm y j := by
    change qubitBitEquiv.symm (x j + t j) = qubitBitEquiv.symm (y j + t j) ↔
      qubitBitEquiv.symm (x j) = qubitBitEquiv.symm (y j)
    rw [qubitBitEquiv.symm.injective.eq_iff, qubitBitEquiv.symm.injective.eq_iff,
      add_left_inj]
  change localEmbed S A (e.symm (x + t)) (e.symm (y + t)) = localEmbed S A (e.symm x) (e.symm y)
  unfold localEmbed
  simp only [hout, hinside]

private theorem bit_phase_pair {U O : Operator (QubitBasis n)} (hu : IsUnitary U)
    {f : Equiv.Perm (BW n)} {u : BW n → ℂˣ} (hm : binaryMonomial U f u)
    (c : BW n) (hf : ∀ x, f x = x + c)
    {S T : Finset (Fin n)} (hs : SupportedOn O S) (ht : SupportedOn (propagate U O) T)
    {x y : BW n} (hn : O ((binaryWordEquiv n).symm x) ((binaryWordEquiv n).symm y) ≠ 0)
    (i : Fin n) (hi : i ∉ S ∪ T) : bitPhaseDifference u i x = bitPhaseDifference u i y := by
  have his : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
  have hit : i ∉ T := fun h => hi (Finset.mem_union_right _ h)
  let e := binaryWordEquiv n
  let t : BW n := coordinateWord i
  let a := O (e.symm x) (e.symm y)
  let b := propagate U O (e.symm (f x)) (e.symm (f y))
  have h1 : b * (u y : ℂ) = (u x : ℂ) * a := monomial_conjugate_entry U hu f u hm O x y
  have h2 : b * (u (y+t) : ℂ) = (u (x+t) : ℂ) * a := by
    have he := monomial_conjugate_entry U hu f u hm O (x+t) (y+t)
    have hshift (v : BW n) : f (v+t) = f v + coordinateWord i := by
      rw [hf,hf,add_right_comm]
    rw [hshift,hshift,binary_supported_entry_shift ht i hit,
      binary_supported_entry_shift hs i his] at he
    exact he
  apply Units.ext
  unfold bitPhaseDifference phaseDifference
  rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val]
  apply (div_eq_div_iff (Units.ne_zero (u x)) (Units.ne_zero (u y))).mpr
  apply mul_right_cancel₀ hn
  calc
    _ = ((u (x+t) : ℂ) * a) * (u y : ℂ) := mul_right_comm _ _ _
    _ = (b * (u y : ℂ)) * (u (y+t) : ℂ) := by rw [← h2, mul_right_comm]
    _ = _ := by rw [h1,mul_right_comm,mul_comm (u x : ℂ)]

/-- At the midpoint depth bound, the first and mixed differences agree
on a pair of words of opposite planted parity. Both selected coordinates
lie in the planted support. -/
theorem midpoint_phase_equalities {q h d : ℕ} (p : BW n) (hp : wordWeight p = d)
    (hd : 2 * q ^ ceilHalf h < d) (hq : 1 ≤ q)
    (L : Layers n q) (hl : L.length ≤ h)
    {f : Equiv.Perm (BW n)} {u : BW n → ℂˣ}
    (hm : binaryMonomial (layerSequenceEval L) f u) (c : BW n) (hf : ∀ x, f x = x + c) :
    ∃ (i j : Fin n) (x y : BW n), i ≠ j ∧ p i = 1 ∧ p j = 1 ∧
      dotProduct p x ≠ dotProduct p y ∧ bitPhaseDifference u i x = bitPhaseDifference u i y ∧
      mixedBitPhaseDifference u i j x = mixedBitPhaseDifference u i j y := by
  obtain ⟨S,T,O,x,y,hS,hT,hs,ht,hxy,hn⟩ := exists_two_cones_parity_probe p (by omega) hq L hl
  have hu := layerSequenceEval_isUnitary L
  have hne : x ≠ y := fun h => hxy (congrArg (dotProduct p) h)
  obtain ⟨i,j,hij,hpi,hpj,hi,hj⟩ := two_planted_sites_outside hu hm c hf hs ht hne hn p (by omega)
  have hbit := bit_phase_pair hu hm c hf hs ht hn i hi
  have hshift : O ((binaryWordEquiv n).symm (x + coordinateWord j))
      ((binaryWordEquiv n).symm (y + coordinateWord j)) ≠ 0 := by
    rw [binary_supported_entry_shift hs j (fun h => hj (Finset.mem_union_left _ h))]
    exact hn
  have hbit' := bit_phase_pair hu hm c hf hs ht hshift i hi
  refine ⟨i,j,x,y,hij,hpi,hpj,hxy,hbit,?_⟩
  rw [mixedBitPhaseDifference_comm u i j x,mixedBitPhaseDifference_comm u i j y]
  change bitPhaseDifference u i (x + coordinateWord j) / bitPhaseDifference u i x =
    bitPhaseDifference u i (y + coordinateWord j) / bitPhaseDifference u i y
  rw [hbit,hbit']

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
