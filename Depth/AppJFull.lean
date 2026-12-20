module

public import Depth.AppJResult
public import Depth.AppJMaskClass

/-!
# Appendix J. The two distances and a minimum-weight protected pair
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open ReviewV2

/-- The neighboring logical pairs on an odd chain of square Shor blocks
give one protected qubit, `M-1` gauge qubits and an anticommuting pair
of minimum-weight bare Paulis. The code works for all gate arities. -/
theorem separation_full (r M : ℕ) (hr : 2 ≤ r) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
      GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
      (∃ X Z : Fin (M*r*r) → SinglePauli,
        BareLogical C.encoding G X ∧ BareLogical C.encoding G Z ∧
        (pauliSupport X).card = M*r ∧ (pauliSupport Z).card = M*r ∧
        pauliMatrix 0 X * pauliMatrix 0 Z = -(pauliMatrix 0 Z * pauliMatrix 0 X)) ∧
      ∀ q : ℕ, 2 ≤ q → nativeCriticalDepth C.encoding q = (Arithmetic.criticalDepth q (M*r) : ℕ∞) := by
  rw [Nat.mul_assoc]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hG := gaugeSystem hodd t
  have hB := bare_distance hodd t
  refine ⟨code hodd t, Subgroup.closure (shorChecks m t ∪ adjacentGenerators m t), ?_⟩
  rw [← gauge_generated hodd t]
  refine ⟨hG, actual_distance hodd t, hB, ?_, ?_⟩
  · let a : Word m := fun _ => 1
    exact ⟨X t a, Z t a, all_X_bare hodd t, all_Z_bare hodd t,
      weight_all_X t m, weight_all_Z t m, protected_anticommute hodd t⟩
  · intro q hq
    have hD : 2 ≤ (m+1)*(t+1) := hr.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (bare_onset (code hodd t) (show 0 < (m+1)*area t by unfold area; positivity)
      (by decide) (show 0 < 2^m by positivity) hq hD hG hB).1

end CriticalDepth.AppendixJ
