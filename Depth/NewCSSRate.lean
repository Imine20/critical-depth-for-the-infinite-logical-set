module

public import Depth.NewCSSFull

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

theorem fixed_distance_rate (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (n k : ℕ) (C : Code n (fun _ => 2) (2^k) 1),
      N < n ∧ 1 - ε < (k : ℝ) / (n : ℝ) ∧ IsCSSCode C ∧ IsStabilizer C ∧
      HasActualDistance C d ∧ ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
        perCodeExponent C q h = (upperEnvelope q d h : ℕ∞) := by
  obtain ⟨M₀,hM₀⟩ := planted_family
  obtain ⟨t,ht⟩ := exists_nat_gt (2/ε)
  let M := M₀ + t + d * Nat.clog 2 d + N + 1
  have h1 : 1 ≤ M := by unfold M; omega
  have htM : t ≤ M := by unfold M; omega
  have hM6 : M ≤ M^6 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right h1 (by decide : 1 ≤ 6))
  obtain ⟨k,C,hk,hCss,hs,hD,_,hu⟩ := hM₀ M (by unfold M; omega) d hd (by unfold M; omega)
  refine ⟨M^6,k,C,lt_of_lt_of_le (by unfold M; omega) hM6,?_,hCss,hs,hD,hu⟩
  have hreal : 0 < (M : ℝ) := by exact_mod_cast h1
  have hM : 2 < (M : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (ht.trans_le (by exact_mod_cast htM))
  have hsmall : M^2 + M^4 ≤ 2 * M^5 := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_right h1 (by decide)) (Nat.pow_le_pow_right h1 (by decide))
  have hkn : M^6 ≤ k + 2*M^5 := by omega
  have hkn' : (M : ℝ)^6 ≤ k + 2*(M : ℝ)^5 := by exact_mod_cast hkn
  rw [Nat.cast_pow]
  apply (lt_div_iff₀ (by positivity : 0 < (M : ℝ)^6)).mpr
  have hstrict := mul_lt_mul_of_pos_right hM (by positivity : 0 < (M : ℝ)^5)
  linarith

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
