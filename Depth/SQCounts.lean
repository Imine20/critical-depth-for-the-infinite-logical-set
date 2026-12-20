module

public import Depth.FaultDepthArithmetic
public import Depth.FaultShorSchedule

/-!
# Counts for the square layout

The seed mask contains c = ⌈n/(q^(h−1)+1)⌉ rows. A single schedule on
all n rows suffices. The compressed mask after j layers has the size
max c ⌈(n−c)/q^j⌉. The expanding mask follows the same counts in reverse.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

variable {n q h : ℕ}

def seeds (n q h : ℕ) := ceilDiv n (cellSize q h)

def count (n q h t : ℕ) :=
  max (seeds n q h) (ceilDiv (n - seeds n q h) (q^t))

theorem seeds_pos (hn : 2 ≤ n) (q h : ℕ) : 0 < seeds n q h :=
  ceilDiv_pos (by omega) _

theorem seeds_le_half (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h) :
    2 * seeds n q h ≤ n := by
  have h3 : 3 ≤ cellSize q h := by
    have hp : q ^ 1 ≤ q ^ (h-1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hp
    unfold cellSize
    omega
  have hc : seeds n q h ≤ n/2 :=
    (ceilDiv_le_iff _ _ _ (by omega : 0 < cellSize q h)).mpr
      (le_trans (by omega : n ≤ (n/2)*3) (Nat.mul_le_mul_left _ h3))
  omega

theorem seeds_groups (n q : ℕ) (hh : 1 ≤ h) :
    ceilDiv (seeds n q h) q = lowerEnvelope q n h := by
  rw [seeds, ceilDiv_comp, lowerEnvelope, groupSize_eq_cells q h hh, Nat.mul_comm q]

theorem count_zero (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h) :
    count n q h 0 = n - seeds n q h := by
  have := seeds_le_half hn hq hh
  rw [count, pow_zero, ceilDiv_one, max_eq_right (by omega)]

theorem count_seed (n : ℕ) (hq : 2 ≤ q) (h : ℕ) :
    count n q h (h-1) = seeds n q h := by
  have hcap : n ≤ seeds n q h * cellSize q h :=
    (ceilDiv_le_iff _ _ _ (by unfold cellSize; omega)).mp le_rfl
  rw [cellSize, Nat.mul_add, mul_one] at hcap
  exact max_eq_left ((ceilDiv_le_iff _ _ _ (pow_pos (by omega : 0 < q) _)).mpr (by omega))

theorem count_one_step (n : ℕ) (hq : 2 ≤ q) (h j : ℕ) :
    count n q h (j+1) ≤ count n q h j ∧
    count n q h j ≤ count n q h (j+1) * q := by
  let a := ceilDiv (n-seeds n q h) (q^j)
  have hq' : 0 < q := by omega
  have h1 : ceilDiv a q ≤ a :=
    (ceilDiv_le_iff _ _ _ hq').mpr (Nat.le_mul_of_pos_right _ hq')
  have h2 : a ≤ ceilDiv a q * q := (ceilDiv_le_iff _ _ _ hq').mp le_rfl
  unfold count
  rw [pow_succ, ← ceilDiv_comp]
  constructor
  · exact max_le_max le_rfl h1
  · exact max_le
      (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ hq'))
      (h2.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

theorem count_le_half (hn : 2 ≤ n) (hq : 2 ≤ q) (hh : 2 ≤ h) {j : ℕ} (hj : 1 ≤ j) :
    count n q h j ≤ n/2 := by
  have hp : q ^ 1 ≤ q ^ j := Nat.pow_le_pow_right (by omega) hj
  rw [pow_one] at hp
  have hc := seeds_le_half hn hq hh
  have hc' := seeds_pos hn q h
  apply max_le (by omega)
  apply (ceilDiv_le_iff _ _ _ (by omega : 0 < q^j)).mpr
  exact le_trans (by omega : n - seeds n q h ≤ (n/2)*2)
    (Nat.mul_le_mul_left _ (by omega))

end CriticalDepth.FaultShorSaturation.Square
