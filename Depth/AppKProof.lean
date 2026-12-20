module

public import Depth.AppKRectangle

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# Arbitrarily delayed continuous control on one logical qubit

For 2 ≤ r < R the first branch has distance R. Short circuits must
implement the same logical unitary on that branch, so the general
finiteness theorem applies with distance R. Both branches have common
Pauli representatives of weight at most R. This yields exact synthesis
at the same depth.
-/

open FaultShorSaturation Manuscript20261114.OneQubitEuler

variable {n R q h : ℕ}

theorem Branches.shallow_subset (X : Branches n) (hq : 2 ≤ q)
    (ht : q ^ h * (X.Tᶜ.card + 1) < X.T.card) (ht' : q ^ h * 2 < X.T.card) :
    nativeLogicalImage X.code.encoding q h ⊆ nativeLogicalImage X.A.encoding q h := by
  rintro x ⟨u,hu,c,hc,W,Z,hw,hx⟩
  have hp : q^u ≤ q^h := Nat.pow_le_pow_right (by omega) hu
  have hW : IsUnitary (W.val ⊗ₖ Z.val) := point_kronecker_isUnitary _ _ W.property Z.property
  exact ⟨u,hu,c,hc,W,Z,branch_invariant hc (by omega) X.ha X.hb X.A.isometry X.B.isometry
    X.ht ((Nat.mul_le_mul_right _ hp).trans_lt ht) ((Nat.mul_le_mul_right _ hp).trans_lt ht')
    _ hW.1 hw,hx⟩

theorem Branches.lower (X : Branches n) (hn : 1 ≤ n) (hq : 2 ≤ q) (hR : 2 ≤ R)
    (hd : DetectsBelow X.A R) (hdim : 1 ≤ X.Tᶜ.card)
    (ht : X.T.card = 1 + (X.Tᶜ.card + 1) * q ^ (criticalDepth q R - 1)) :
    (criticalDepth q R : ℕ∞) ≤ nativeCriticalDepth X.code.encoding q := by
  unfold nativeCriticalDepth
  apply le_sInf
  rintro _ ⟨h,hp,rfl,hinf⟩
  apply ENat.natCast_le_natCast.mpr
  by_contra! hlt
  have hcard : q^h * (X.Tᶜ.card + 1) < X.T.card := by
    have hpow : q^h ≤ q^(criticalDepth q R - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [ht,mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (by omega)
  have hsmall : q^h * 2 < X.T.card :=
    (Nat.mul_le_mul_left _ (show 2 ≤ X.Tᶜ.card + 1 by omega)).trans_lt hcard
  have hf := (nativeTheoremOne_proved n 2 1 R (fun _ => 2) hn le_rfl le_rfl hR
    X.A.encoding X.A.isometry hd q h hq hp hlt).1
  exact hinf (hf.subset (X.shallow_subset hq hcard hsmall))

theorem arrays_upper {m l : ℕ} (f : Grid m m ↪ Fin n) (hl : l ≤ m)
    (ht : (sites f)ᶜ.Nonempty) (hn : 1 ≤ n) (hq : 2 ≤ q) (hm : 2 ≤ m+1) :
    nativeExactDepth (arrays f hl ht).code.encoding q ≤ (criticalDepth q (m+1) : ℕ∞) := by
  apply nativeExactDepth_le_criticalDepth_of_shell (arrays f hl ht).code hn q (m+1) hq hm
    _ _ (arrays_X f hl ht) (arrays_Z f hl ht)
  · rw [lift_weight]
    have h : (pauliSupport (xWord m m)).card = m+1 := fullXColumn_support_card 0
    rw [h]
    exact (Nat.clog_le_iff_le_pow (show 1 < q by omega)).mp le_rfl
  · rw [lift_weight]
    exact zWord_weight.trans ((Nat.clog_le_iff_le_pow (show 1 < q by omega)).mp le_rfl)

/-- Appendix K, including the specified number of marker and data qubits. -/
theorem delayed_control (r R q : ℕ) (hr : 2 ≤ r) (hrR : r < R) (hq : 2 ≤ q) :
    ∃ C : Code (1 + (R^2 + 1) * q^(criticalDepth q R - 1) + R^2) (fun _ => 2) 2 1,
      ¬ IsStabilizer (k := 1) C ∧ HasActualDistance C r ∧
      nativeCriticalDepth C.encoding q = (criticalDepth q R : ℕ∞) ∧
      nativeExactDepth C.encoding q = (criticalDepth q R : ℕ∞) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  let M := 1 + ((m+1)^2 + 1) * q^(criticalDepth q (m+1) - 1)
  let N := M + (m+1)^2
  have hM : l+1 < M := by
    have hpow : 0 < q^(criticalDepth q (m+1) - 1) := pow_pos (by omega : 0 < q) _
    have hprod := Nat.le_mul_of_pos_right ((m+1)^2 + 1) hpow
    have hlt : l+1 < (m+1)^2 + 1 := by nlinarith
    unfold M
    omega
  have hn : 1 ≤ N := by unfold N; omega
  let f : Grid m m ↪ Fin N := Fin.castLEEmb (by unfold N; rw [pow_two]; omega)
  have hsites : (sites f).card = (m+1)^2 := by simp [sites,pow_two]
  have hc : (sites f)ᶜ.card = M := by
    rw [Finset.card_compl,hsites,Fintype.card_fin]
    exact Nat.add_sub_cancel _ _
  have ht : (sites f)ᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hl : l ≤ m := by omega
  let X := arrays f hl ht
  have hT : X.T.card = M := hc
  have hTc : X.Tᶜ.card = (m+1)^2 := by
    change (sites f)ᶜᶜ.card = _
    rwa [compl_compl]
  obtain ⟨ha,hb⟩ := grid_distance f hl ht
  obtain ⟨hd,hns⟩ := X.distance_and_type ha.1 hb hrR (hM.trans_eq hT.symm)
  have hlow : (criticalDepth q (m+1) : ℕ∞) ≤ nativeCriticalDepth X.code.encoding q :=
    X.lower hn hq (by omega) ha.1 (by rw [hTc]; exact Nat.succ_le_of_lt (by positivity))
      (by rw [hT,hTc])
  have hup : nativeExactDepth X.code.encoding q ≤ (criticalDepth q (m+1) : ℕ∞) :=
    arrays_upper f hl ht hn hq (by omega)
  have hce : nativeCriticalDepth X.code.encoding q ≤ nativeExactDepth X.code.encoding q :=
    (le_max_left _ _).trans (max_nativeCriticalDepth_nativeDenseDepth_le_nativeExactDepth
      X.code.encoding q le_rfl)
  exact ⟨X.code,hns,hd,le_antisymm (hce.trans hup) hlow,le_antisymm hup (hlow.trans hce)⟩

end CriticalDepth.Delayed
