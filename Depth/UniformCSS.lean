module

public import Depth.CSSUpperSaturationFamily

/-!
# A fixed CSS code across circuit arities

Choose the check spaces at scale R before the arity and depth are known.
The support estimates require only the inequality q^h ≤ R.
-/

@[expose] public section
noncomputable section

namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript CriticalDepth.FaultSupportPreserving
open CriticalDepth.Manuscript20261114.CSSCode
open CriticalDepth.FaultDepthArithmetic CriticalDepth.FaultNativeModel
open scoped ENat Matrix
set_option maxHeartbeats 2000000

theorem uniform_css (R : ℕ) (hR : 2 ^ 20 ≤ R) :
    ∃ (k : ℕ) (C : Code (R^12) (fun _ => 2) (2^k) 1),
      k = R^12 - R^4 - R^6 ∧ IsStabilizer C ∧ HasActualDistance C (R^2) ∧
      ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → q^h ≤ R →
        perCodeExponent C q h = (upperEnvelope q (R^2) h : ℕ∞) ∧
        ∀ (L : Layers (R^12) q), L.length ≤ h → ∀ W, Implements C (layerSequenceEval L) W →
          ∃ (x z : Fin (R^12) → SinglePauli) (a : ℂˣ), star (a : ℂ) * (a : ℂ) = 1 ∧
            layerSequenceEval L = (a : ℂ) • tensorEntries (fun i => (x i).matrix * (z i).matrix) := by
  obtain ⟨H, J, p, S, hH, hJ, hp, hpd, hDual⟩ := exists_rigid_checkSpaces R hR
  obtain ⟨B, hRows, hB⟩ := exists_css_check_matrix J
  have hd : 2 ≤ cssDistance R := by
    have hR2 : 2 ≤ R := (by decide : 2 ≤ 2 ^ 20).trans hR
    unfold cssDistance
    nlinarith
  have hp₀ : p ≠ 0 := by
    rintro rfl
    simp [wordWeight] at hpd
    omega
  have hpJ : p ∉ J := by
    intro h
    have hDist := S.zDistance p h hp₀
    rw [hH, hJ, hpd] at hDist
    exact (not_lt_of_ge (cssDistance_le_deletionThreshold R (by omega))) hDist
  have hdR : cssDistance R ≤ R * (Module.finrank CSSBit H + 1) := by
    rw [hH]
    exact cssDistance_le_supportBound R (by omega)
  let C := physicalCSSCode H J S.compatible
  have hdist : HasActualDistance C (cssDistance R) :=
    physicalCSSCode_hasActualDistance H J S.compatible hDual
      (fun w hw hn => hdR.trans (S.zDualDistance w hw hn).le) p hp hpJ hpd
  have hs := physicalCSSCode_isStabilizer H J S.compatible
  refine ⟨cssLogicalQubits H J, C, ?_, hs, hdist, ?_⟩
  · rw [cssLogicalQubits_eq_sub H J S.compatible, hH, hJ]
    rfl
  intro q h hq hh hpow
  have bound (j : ℕ) (hj : j ≤ h) : q^j ≤ R :=
    (Nat.pow_le_pow_right (by omega) hj).trans hpow
  constructor
  · apply perCodeExponent_eq_upper_of_preservesSupports C hs hdist hd hq hh
    intro e
    exact physicalCSS_exactCircuit_preservesSupports H J q R (by omega) (by omega) S B
      hRows hB e.layers (bound _ e.depth) e.logical e.exactAction
  · intro L hL W hW
    obtain ⟨x,z,a,ha,he⟩ := physicalCSS_exactCircuit_tensorPauli H J q R
      (by omega) (by omega) S B hRows hB L (bound _ hL) W hW
    exact ⟨cssXWord x, cssZWord z, a, ha, he⟩

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
