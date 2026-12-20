module

public import Depth.NewCSSPhysical

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000

open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
open CriticalDepth.Arithmetic CriticalDepth.FaultNativeModel CriticalDepth.FaultDepthArithmetic
open CriticalDepth.FaultSupportPreserving CriticalDepth.PauliGroup
open scoped ENat

theorem saturation_of_physical {k d : ℕ} (C : Code n (fun _ => 2) (2^k) 1)
    (hs : IsStabilizer C) (hD : HasActualDistance C d) (hd : 2 ≤ d)
    (hphys : ∀ q h : ℕ, 1 ≤ q → 2 * q ^ ceilHalf h < d → PhysicalPauli C q h)
    (q h : ℕ) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  by_cases hsmall : 2 * q ^ ceilHalf h < d
  · apply perCodeExponent_eq_upper_of_preservesSupports C hs hD hd hq hh
    intro e
    obtain ⟨c,P,_,he⟩ := hphys q h (by omega) hsmall e.layers e.depth e.logical e.exactAction
    rw [he,pauliMatrix_zero_eq_tensorEntries]
    exact preservesSupports_smul (preservesSupports_tensorEntries _ (fun i => singlePauli_isUnitary (P i))) c
  · apply le_antisymm (CriticalDepth.FaultNativeCeiling.perCodeExponent_ceiling C hs hD hd hq hh)
    apply le_trans _ (perCodeExponent_floor C q d h (by omega) hD.1)
    apply ENat.natCast_le_natCast.mpr
    apply le_trans _ (show 1 ≤ lowerEnvelope q d h from ceilDiv_pos (by omega : 0 < d) _)
    exact (ceilDiv_le_iff d _ 1 (by omega)).mpr (by rw [one_mul]; omega)

theorem log_threshold (s : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → s ≤ Nat.clog 2 M :=
  ⟨2^s, fun _ h => (Nat.clog_pow 2 s (by decide)).symm.le.trans (Nat.clog_mono_right 2 h)⟩

/-- A single threshold works simultaneously for all admissible distances.
The same code attains the upper bound for every arity and depth. -/
theorem planted_family :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ d : ℕ, 2 ≤ d → d * Nat.clog 2 d ≤ M →
      ∃ (k : ℕ) (C : Code (M^6) (fun _ => 2) (2^k) 1),
        k = M^6 - M^2 - M^4 ∧ IsCSSCode C ∧ IsStabilizer C ∧ HasActualDistance C d ∧
        (∀ q h : ℕ, 1 ≤ q → 2 * q ^ ceilHalf h < d → PhysicalPauli C q h) ∧
        ∀ q h : ℕ, 2 ≤ q → 1 ≤ h → perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  obtain ⟨M₀,hlog₀⟩ := log_threshold 16384
  refine ⟨M₀, ?_⟩
  intro M hM d hd hdM
  have hlog := hlog₀ M hM
  have g := scale_for_paper hlog hd hdM
  have hw : d ≤ d^2+1 := by nlinarith
  obtain ⟨p,hp⟩ := plantWordOfWeight_exists (M^6) d
    (hw.trans ((Nat.le_succ _).trans g.low))
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [wordWeight] at hp
    omega
  obtain ⟨H,J,S,hH,hJ⟩ := exists_planted_checks g p hp0 (hp.le.trans hw)
  let C := physicalCSSCode H J S.compatible
  have hs := physicalCSSCode_isStabilizer H J S.compatible
  have hd' := S.actual g.arity hd hp hw
  have hphys : ∀ q h : ℕ, 1 ≤ q → 2 * q ^ ceilHalf h < d → PhysicalPauli C q h :=
    fun _ _ hq hsmall => planted_physical S hd hp hq hsmall
  refine ⟨cssLogicalQubits H J,C,?_,physical_is_CSS H J S.compatible,hs,hd',hphys,
    saturation_of_physical C hs hd' hd hphys⟩
  rw [cssLogicalQubits_eq_sub H J S.compatible,hH,hJ]

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
