module

public import Depth.AppJResult
public import Depth.AppKCorollaries
public import Depth.NewCSSScale

@[expose] public section
noncomputable section
namespace CriticalDepth
open Manuscript ReviewV2 Arithmetic
open scoped ENat
set_option maxHeartbeats 1500000

/-- An arbitrarily late onset with fixed dressed distance and one protected qubit. -/
theorem gauge_unbounded (r q H : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ M : ℕ, 3 ≤ M ∧ Odd M ∧
      ∃ (C : Code (M*r*r) (fun _ => 2) 2 (2^(M-1))) (G : PauliGroupOn (M*r*r)),
        GaugeSystem C.encoding G ∧ HasActualDistance C r ∧ BareMinimum C.encoding G (M*r) ∧
        (H : ℕ∞) < nativeCriticalDepth C.encoding q ∧ nativeCriticalDepth C.encoding q < ⊤ := by
  let M := 2*(q^H+1)+1
  have hM : 3 ≤ M := by unfold M; omega
  have ho : Odd M := ⟨_,rfl⟩
  obtain ⟨C,G,hG,hd,hb,hi⟩ := AppendixJ.separation r M hr hM ho
  refine ⟨M,hM,ho,C,G,hG,hd,hb,?_⟩
  have hlog : H < Nat.clog q (M*r) := by
    by_contra! hh
    have he := (Nat.clog_le_iff_le_pow (show 1 < q by omega)).mp hh
    have hle : M ≤ M*r := Nat.le_mul_of_pos_right _ (by omega)
    unfold M at *
    omega
  rw [hi q hq]
  exact ⟨ENat.natCast_lt_natCast.mpr (by unfold criticalDepth; omega), ENat.natCast_lt_top _⟩

/-- Even an affine upper bound in the logarithm fails for every fixed arity. -/
theorem beyond_logarithmic (q A B N : ℕ) (hq : 2 ≤ q) :
    ∃ r n : ℕ, N < r ∧ 2 ≤ r ∧
      ∃ C : Code n (fun _ => 2) 2 1, ¬ IsStabilizer (k := 1) C ∧ HasActualDistance C r ∧
        ((A * Nat.clog q r + B : ℕ) : ℕ∞) < nativeCriticalDepth C.encoding q ∧
        nativeCriticalDepth C.encoding q = nativeExactDepth C.encoding q ∧
        nativeExactDepth C.encoding q < ⊤ := by
  let l := q*(A+B+1)+N+4
  let r := 2^l
  have hl : 4 ≤ l := by unfold l; omega
  have hN : N < l := by unfold l; omega
  have hr : l < r := Nat.lt_two_pow_self
  obtain ⟨n,t,C,hs,hd,hi,he,ht,_⟩ := Delayed.linear_onset r q (by omega) hq
  have hlog : Nat.clog q r ≤ l := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hq l)
  have hbig : q * (A * Nat.clog q r + B + 1) ≤ r := by
    calc
      _ ≤ q * ((A+B+1)*l) := by
        apply Nat.mul_le_mul_left
        have h1 := Nat.mul_le_mul_left A hlog
        have h2 := Nat.le_mul_of_pos_right B (by omega : 0 < l)
        nlinarith
      _ ≤ l^2 := by
        rw [← Nat.mul_assoc,pow_two]
        exact Nat.mul_le_mul_right _ (by unfold l; omega)
      _ ≤ r := Manuscript20261114.CSSCheckSpaces.square_le_two_pow l hl
  refine ⟨r,n,by omega,by omega,C,hs,hd,?_,hi.trans he.symm,by rw [he]; exact ENat.natCast_lt_top _⟩
  · rw [hi]
    apply ENat.natCast_lt_natCast.mpr
    by_contra! h
    have hlt := Nat.mul_le_mul_left q (Nat.succ_le_succ h)
    have hbad := ht.trans (hlt.trans hbig)
    omega
end CriticalDepth
