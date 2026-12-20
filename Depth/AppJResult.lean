module

public import Depth.AppJProtected
public import Depth.AppJStabilizer

/-!
# Appendix J. Separation of bare and dressed distances
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open ReviewV2

/-- On an odd number of square Shor blocks the same subsystem code has dressed
distance `r` and bare distance `M*r`, for every gate arity bound `q ≥ 2`. -/
theorem separation (r M : ℕ) (hr : 2 ≤ r) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
      GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
      ∀ q : ℕ, 2 ≤ q → nativeCriticalDepth C.encoding q = (Arithmetic.criticalDepth q (M*r) : ℕ∞) := by
  rw [Nat.mul_assoc]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hG := gaugeSystem hodd t
  have hB := bare_distance hodd t
  refine ⟨code hodd t, Subgroup.closure (shorChecks m t ∪ adjacentGenerators m t), ?_⟩
  rw [← gauge_generated hodd t]
  refine ⟨hG, actual_distance hodd t, hB, ?_⟩
  intro q hq
  have hD : 2 ≤ (m+1)*(t+1) := hr.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (bare_onset (code hodd t) (show 0 < (m+1)*area t by unfold area; positivity)
    (by decide) (show 0 < 2^m by positivity) hq hD hG hB).1

end CriticalDepth.AppendixJ
