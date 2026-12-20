module

public import Depth.AppKProof

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# Growth of the delayed threshold

At fixed distance any finite depth bound can be exceeded. Taking the
second distance to be 2^r gives an explicit two-sided linear estimate.
-/

theorem unbounded_onset (r q H : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ n : ℕ, ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧
      HasActualDistance C r ∧ (H : ℕ∞) < nativeCriticalDepth C.encoding q ∧
      nativeCriticalDepth C.encoding q = nativeExactDepth C.encoding q ∧
      nativeExactDepth C.encoding q < ⊤ := by
  let R := r + q^H + 1
  have hrR : r < R := by unfold R; omega
  have hlog : H < Nat.clog q R := by
    by_contra! hh
    have he := (Nat.clog_le_iff_le_pow (show 1 < q by omega)).mp hh
    unfold R at he
    omega
  obtain ⟨C,hs,hd,hi,he⟩ := delayed_control r R q hr hrR hq
  refine ⟨_,C,hs,hd,?_,hi.trans he.symm,?_⟩
  · rw [hi]
    exact ENat.natCast_lt_natCast.mpr (by unfold criticalDepth; omega)
  · rw [he]
    exact ENat.natCast_lt_top _

theorem linear_onset (r q : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ n t : ℕ, ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧
      HasActualDistance C r ∧ nativeCriticalDepth C.encoding q = (t : ℕ∞) ∧
      nativeExactDepth C.encoding q = (t : ℕ∞) ∧ 2*r ≤ q * (t+1) ∧ t < 2*r := by
  obtain ⟨C,hs,hd,hi,he⟩ := delayed_control r (2^r) q hr (Nat.lt_two_pow_self) hq
  let s := Nat.clog q (2^r)
  have hu : s ≤ r :=
    (Nat.clog_le_iff_le_pow (show 1 < q by omega)).mpr (Nat.pow_le_pow_left hq r)
  have hl : r ≤ q*s := by
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    rw [pow_mul]
    exact ((Nat.clog_le_iff_le_pow (show 1 < q by omega)).mp (le_refl s)).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le s)
  have hp : 1 ≤ s := clog_pos_of_two_le q (2^r) hq (hr.trans (Nat.lt_two_pow_self).le)
  refine ⟨_,criticalDepth q (2^r),C,hs,hd,hi,he,?_,?_⟩
  · change 2*r ≤ q * (2*s-1+1)
    rw [Nat.sub_add_cancel (by omega),← Nat.mul_assoc,Nat.mul_comm q 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hl
  · change 2*s-1 < 2*r
    omega

end CriticalDepth.Delayed
