module

public import Depth.ShorLowerSaturation
public import Depth.ShorNativeSaturation

/-!
# A square Shor code independent of the circuit parameters

The indexed schedule groups rows into full blocks of q^h + q. If this
number divides the distance, the rectangular construction fits exactly
on the square. Equal envelopes require no divisibility hypothesis.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.FaultShorSaturation

open CriticalDepth.Arithmetic CriticalDepth.Manuscript
open CriticalDepth.FaultDepthArithmetic CriticalDepth.FaultNativeModel
open CriticalDepth.FaultCircuitSupport CriticalDepth.FaultHistoryGeometry
open CriticalDepth.IndependentFaultHistories CriticalDepth.ShorFaultWitness
open scoped ENat Topology

set_option maxHeartbeats 2000000

theorem full_block_saturation {rows c q h : ℕ} (r : Fin rows) (hd : 2 ≤ c+1)
    (hq : 2 ≤ q) (hh : 2 ≤ h)
    (he : rows = ShorRows (lowerEnvelope q (c+1) h) q h) :
    perCodeExponent (physicalShorCode (columns := c) r) q h =
      (lowerEnvelope q (c+1) h : ℕ∞) := by
  subst rows
  let g := lowerEnvelope q (c+1) h
  have hg : 0 < g := ceilDiv_pos (by omega) _
  let seed : Cell q h := ⟨0, by unfold cellSize; omega⟩
  obtain ⟨S⟩ := exists_indexedCellSchedule q h hq hh seed
  have hrows : ShorRows g q h = g * (q ^ h + q) :=
    congrArg (fun x => g * x) (groupSize_eq_cells q h (by omega)).symm
  have hside : c + 1 ≤ ShorRows g q h := by
    rw [hrows]
    exact (ceilDiv_le_iff _ _ _ (by omega)).mp le_rfl
  let j : Fin (c + 1) := 0
  let C := physicalShorCode (columns := c) r
  let L := shorGroupedCircuit (g := g) (c := c + 1) S
  have hlen : L.length = h := shorGroupedCircuit_length S hh
  let e : Experiment C q h :=
    ⟨L, hlen.le, 1, shorGroupedCircuit_implements_one S r j (by omega), uniformLaw L⟩
  obtain ⟨x, y, hxy, hxg, hyg, hx, hy⟩ := exists_shorGrouped_histories S (by omega) hh hg j
  let E := shorCellLayout g q h (c + 1)
  let eWord := shorWordLinearEquiv (ShorRows g q h) (c + 1)
  let a := eWord (liftCellWord E (chooseShorColumn j) (mark (Finset.univ.erase S.pivot)))
  let b := eWord (liftCellWord E (chooseShorColumn j) (mark {S.pivot}))
  have hab : a + b = fullXColumn j := by
    change eWord _ + eWord _ = _
    rw [← map_add]
    exact S.column_partition j
  obtain ⟨hSat, hO, a₀, ha₀, hΩ⟩ := ShorFaultWitnessAmbiguity.physicalShorCode_saturates_of_X_mask_partition
    r hside (by omega) e x y hxy a b j hx hy hab hxg hyg
  exact hSat

theorem square_shor (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : Code (d * d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧ ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
      (h = 1 ∨ lowerEnvelope q d h = upperEnvelope q d h ∨ (q^h + q) ∣ d) →
      perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let r : Fin (c+1) := 0
  let C := physicalShorCode (columns := c) r
  have hs : IsStabilizer C := physicalShorCode_isStabilizer r
  have hD : HasActualDistance C (c+1) := physicalShorCode_hasActualDistance r le_rfl
  refine ⟨C,hs,hD,?_⟩
  intro q h hq hh hcases
  by_cases he : h = 1
  · subst h
    exact physicalShorCode_saturates_at_depth_one r le_rfl hd hq
  rcases hcases with h1 | heq | hdiv
  · contradiction
  · apply le_antisymm _ (perCodeExponent_floor C q _ h (by omega) hD.1)
    rw [heq]
    exact FaultNativeCeiling.perCodeExponent_ceiling C hs hD hd hq hh
  apply full_block_saturation r hd hq (by omega)
  have hb : 0 < q^h + q := by omega
  rw [show ShorRows (lowerEnvelope q (c+1) h) q h =
      lowerEnvelope q (c+1) h * (q^h + q) from
      congrArg (fun x => lowerEnvelope q (c+1) h * x) (groupSize_eq_cells q h hh).symm]
  apply le_antisymm ((ceilDiv_le_iff _ _ _ hb).mp le_rfl)
  obtain ⟨m,hm⟩ := hdiv
  calc
    _ ≤ m * (q^h + q) := Nat.mul_le_mul_right _
      ((ceilDiv_le_iff _ _ _ hb).mpr ((hm.trans (Nat.mul_comm _ _)).le))
    _ = _ := (Nat.mul_comm _ _).trans hm.symm

end CriticalDepth.FaultShorSaturation
