module

public import Depth.NewCSSAffine
public import Depth.NewCSSMixed
public import Depth.NewCSSPhaseEnd
public import Depth.CSSTwoPhases
public import Depth.PauliGroup

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000

open CriticalDepth.Arithmetic
open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
open CriticalDepth.Manuscript20261114.CSSCode
open CriticalDepth.FaultCircuitSupport CriticalDepth.FaultNativeModel CriticalDepth.FaultSupportPreserving
open scoped ENat Matrix


/-- Every exact shallow physical circuit is a scalar multiple of a tensor Pauli. -/
theorem planted_exactCircuit_tensorPauli
    (H J : Submodule CSSBit (CSSWord n)) (q R : ℕ) (hq : 1 ≤ q) (hRpos : 1 ≤ R)
    (seed : BW n) (S : PlantedChecks H J seed R)
    (hs : 2 ≤ wordWeight seed) (hw : wordWeight seed ≤ R+1)
    (h : ℕ) (hcutdepth : 2 * q ^ ceilHalf h < wordWeight seed)
    (B : Matrix (Fin (Module.finrank CSSBit J)) (Fin n) CSSBit)
    (hRows : Function.Injective (fun a : Fin (Module.finrank CSSBit J) → CSSBit => a ᵥ* B))
    (hB : ∀ w : CSSWord n, w ∈ J ↔ ∃ a : Fin (Module.finrank CSSBit J) → CSSBit, a ᵥ* B = w)
    (L : Layers n q) (hl : L.length ≤ h) (hdepth : q ^ L.length ≤ R)
    (W : Operator (Fin (2 ^ cssLogicalQubits H J)))
    (hW : Implements (physicalCSSCode H J S.compatible) (layerSequenceEval L) W) :
    ∃ (x z : CSSWord n) (phase : ℂˣ), star (phase : ℂ) * (phase : ℂ) = 1 ∧
      layerSequenceEval L = (phase : ℂ) •
        tensorEntries (fun i => (cssXWord x i).matrix * (cssZWord z i).matrix) := by
  classical
  let U := layerSequenceEval L
  let D := Module.finrank CSSBit H + 1
  let b := Module.finrank CSSBit J
  let cutoff := max (R * D) ((b + 1) * (R + 1) + R)
  have hD : 2 ≤ D := by have := S.xDimension; omega
  have hRD : R ≤ R * D := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hU : IsUnitary U := layerSequenceEval_isUnitary L
  obtain ⟨f, u, hunit, hform⟩ := physicalCSS_exactCircuit_monomial H J S.compatible
    q R hq (fun v hv hn => hRD.trans_lt (S.xDistance v hv hn))
    S.xDistance (fun v hv hn => (le_max_left _ _).trans_lt (S.zDistance v hv hn))
    S.zDualDistance L hdepth W hW
  obtain ⟨p, v, hm, hvunit⟩ := exists_binaryMonomial_of_basis_form U f u hunit hform
  obtain ⟨hCoset, hPhase⟩ := binaryMonomial_implements_preserves_cosets H J S.compatible hm hW
  let rows (i : Fin n) := layerSequenceCone (L.reverse.map Layer.adjoint) {i}
  let cols (i : Fin n) := layerSequenceCone L {i}
  have hrows : ∀ i : Fin n, (rows i).card ≤ R := by
    intro i
    have h := layerSequenceCone_card_le (L.reverse.map Layer.adjoint) {i} hq
    exact (by simpa [rows] using h : (rows i).card ≤ q ^ L.length).trans hdepth
  have hcols : ∀ i : Fin n, (cols i).card ≤ R := by
    intro i
    have h := layerSequenceCone_card_le L {i} hq
    exact (by simpa [cols] using h : (cols i).card ≤ q ^ L.length).trans hdepth
  have hrow (i : Fin n) :
      SupportedOn (propagate U.conjTranspose (pauliMatrix 0 (singleSitePauli i .Z))) (rows i) := by
    change SupportedOn (propagate (layerSequenceEval L).conjTranspose _) _
    rw [← Matrix.star_eq_conjTranspose, ← layerSequenceEval_reverse_adjoint]
    exact layerSequence_conjugate_supportedOn _ {i}
      (singleSitePauli_supportedOn {i} i (by simp) .Z)
  have hcol (i : Fin n) :
      SupportedOn (propagate U (pauliMatrix 0 (singleSitePauli i .X))) (cols i) :=
    layerSequence_conjugate_supportedOn L {i} (singleSitePauli_supportedOn {i} i (by simp) .X)
  have hseed : seed ≠ 0 := by
    rintro rfl
    simp [wordWeight] at hs
  have hp : ∀ x, p x = x + p 0 := by
    obtain ⟨F,hF,hAff⟩ := planted_affine_of_coset_preservation H (cssOrthogonal J) R D hD
      (cssShortOrthogonalityTests H) seed hseed S.short S.allowedProjection
      (fun v hv hle => by
        by_contra hn
        exact (not_le_of_gt (S.xDistance v hv hn)) hle)
      p p.bijective rows cols hrows hcols
      (fun i => monomial_permutation_dependsOn hU hm i (rows i) (hrow i))
      (fun j => monomial_bitDifference_zero_of_outside hU hm j (cols j) (hcol j)) hCoset
    have hPres := planted_allowed_preserved H J S.compatible hm hW
    have hId : F = 1 := by
      apply S.linear_id hRpos hseed hw F hF
      intro x hx
      have hh := (cssOrthogonal J).sub_mem (hPres x hx) (hPres 0 (cssOrthogonal J).zero_mem)
      rw [hAff x,add_sub_cancel_right] at hh
      exact hh
    simpa only [hId,Matrix.one_mulVec] using hAff
  obtain ⟨i,j,x,y,hij,hpi,hpj,hxy,hbit,hmixed⟩ :=
    midpoint_phase_equalities seed rfl hcutdepth hq L hl hm (p 0) hp
  have hloc (i : Fin n) : DependsOn (cols i) (bitPhaseDifference v i) :=
    (monomial_translate_phaseDifference_dependsOn hU hm (p 0) hp i (cols i) (hcol i)).2
  have hInv : ∀ a ∈ H, ∀ x ∈ cssOrthogonal J, phaseDifference a v x = 1 := by
    intro a ha x hx
    simp [phaseDifference, hPhase a ha x hx]
  have hL (i : Finset (Fin n)) (hi : i.card ≤ R) :
      ∀ x : CSSWord n, ∃ y ∈ cssOrthogonal J, ∀ j ∈ i, y j = x j :=
    S.allowedProjection i (hi.trans hRD)
  have hcut : (b + 1) * (R + 1) + R ≤ cutoff := le_max_right _ _
  have hT₁ : R + 2 ≤ cutoff := by
    have h : 1 * (R + 1) ≤ (b + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hT₂ : 1 + (b + 1) * (R + 1) ≤ cutoff := by omega
  have hdB : ∀ w : CSSWord n, w ≠ 0 → (∃ a : Fin b → CSSBit, a ᵥ* B = w) →
      cutoff < wordWeight w := fun w hw h => S.zDistance w ((hB w).mpr h) hw
  have hpar := mixed_parity_of_short_light_cones H (cssOrthogonal J) B
    hRows (fun w => (kernel_iff_cssOrthogonal_of_check_rows J B hB w).mp)
    R cutoff hT₁ hT₂ hdB v seed S.short hL hInv
    (fun i => ⟨cols i, hcols i, hloc i⟩)
  have hMixed := all_mixed_equal seed v hpar hij hpi hpj hxy hmixed
  have hH : HasProjection H 1 := by
    apply hasProjection_of_dualWeightAbove
    intro w hn hw'
    by_contra! hle
    have he := (S.short w ((cssOrthogonal_mem H w).mpr hw') (by omega)).resolve_left hn
    exact (not_le_of_gt hs) (he ▸ hle)
  have hQ : ∀ i, wordWeight (fun j => mixedPhaseMatrix v i j) ≤ R := by
    intro i
    refine (wordWeight_le_of_supported (S := cols i) ?_).trans (hcols i)
    intro j hj
    by_cases hij : i = j
    · subst j
      simp [mixedPhaseMatrix]
    · apply (mixedPhaseMatrix_eq_zero_iff v i j hij).mpr
      by_contra hn
      exact hj (phaseNeighbors_le_of_dependence v i (cols i) (hloc i)
        ((phaseNeighbors_mem_iff v i j).mpr ⟨hij, 0, hn⟩))
  obtain ⟨z, hz⟩ := phase_is_Pauli_of_planted_exclusion_of_check_rows H J v hMixed
    hQ hInv hH B hRows hB
    (fun w hw hn => by
      have hp : (b + 1) * 1 ≤ (b + 1) * (R + 1) := Nat.mul_le_mul_left _ (by omega)
      exact (by omega : b + 1 ≤ cutoff).trans_lt (S.zDistance w hw hn))
    S.symmetricKill seed S.short ⟨i,x,y,hpi,hxy,hbit⟩
  refine ⟨p 0, z, v 0, ?_, ?_⟩
  · exact hvunit 0
  · apply monomialTranslation_eq_smul_tensorPauli U (p 0) z (v 0)
    intro x y
    let x' := binaryWordEquiv n x
    let y' := binaryWordEquiv n y
    have hf := hp y'
    have hz' := congrArg (fun w : ℂˣ => (w : ℂ)) (hz y')
    have he := hm x' y'
    rw [hf, hz', Units.val_mul] at he
    dsimp only [x', y'] at he
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he


end CriticalDepth.Manuscript20261114.CSSCheckSpaces
