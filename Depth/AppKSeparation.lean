module

public import Depth.AppKLight

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# Separating the marker projectors

Every output marker has the same action on the encoded subspace. Given
two input markers, we can choose an output whose pullback avoids both.
One more choice avoids all data and one input marker simultaneously.
-/

variable {n q h : ℕ} {T : Finset (Fin n)} {A B Y : Enc n}

theorem scale_cancel {z : ℂ} (hz : z ≠ 0) {P Q : Enc n} (he : z • P = z • Q) : P = Q := by
  simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using congrArg
    (fun X : Enc n => z⁻¹ • X) he

theorem image_at_marker (hA : Sector T 0 A) (hB : Sector T 1 B)
    (D : Operator (QubitBasis n)) (hY : D * mix A B = Y)
    (i : Fin n) (hi : i ∈ T) (hc : Commute (marker i) D) :
    marker i * Y = a • (D * A) := by
  rw [← hY,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,mix,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,hA.left i hi,hB.right i hi,smul_zero,add_zero,Matrix.mul_smul]

theorem pull_sectors {c : NativeCircuit n (fun _ => 2) h} (hc : NativeCircuitAllowed q c)
    (hq : 1 ≤ q) (hA : Sector T 0 A) (hB : Sector T 1 B)
    (ht : T.Nonempty) (hsize : q^h * (Tᶜ.card + 1) < T.card)
    (htwo : q^h * 2 < T.card) (hY : ∀ j ∈ T, pull (nativeCircuitEval c).val j * mix A B = Y) :
    ∃ j ∈ T, ∃ u v : ℂ, pull (nativeCircuitEval c).val j * A = u • A ∧
      pull (nativeCircuitEval c).val j * B = v • B := by
  classical
  obtain ⟨t,ht⟩ := ht
  have hproj (i : Fin n) (hi : i ∈ T) : marker i * Y = marker t * Y := by
    let S : Finset (Fin n) := {i,t}
    have hcard : S.card ≤ 2 := (Finset.card_insert_le i {t}).trans (by simp)
    obtain ⟨j,hj,hs⟩ := avoid_native (S := S) hc hq ((Nat.mul_le_mul_left _ hcard).trans_lt htwo)
    have hsi : Disjoint {i} Sᶜ := by simp [S]
    have hst : Disjoint {t} Sᶜ := by simp [S]
    exact (image_at_marker hA hB _ (hY j hj) _ hi
      ((marker_supported i).commute hs hsi)).trans
      (image_at_marker hA hB _ (hY j hj) _ ht
        ((marker_supported t).commute hs hst)).symm
  let S := insert t Tᶜ
  have hcard : S.card ≤ Tᶜ.card + 1 := Finset.card_insert_le _ _
  obtain ⟨j,hj,hs⟩ := avoid_native (S := S) hc hq ((Nat.mul_le_mul_left _ hcard).trans_lt hsize)
  let D := pull (nativeCircuitEval c).val j
  have hd : SupportedOn D T := hs.mono (by
    intro i hi
    by_contra hn
    exact (Finset.mem_compl.mp hi) (Finset.mem_insert_of_mem (Finset.mem_compl.mpr hn)))
  have hat : marker t * Y = a • (D * A) :=
    image_at_marker hA hB _ (hY j hj) _ ht ((marker_supported t).commute hs (by simp [S]))
  have hbt : Y - marker t * Y = b • (D * B) := by
    rw [hat, ← hY j hj, mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact add_sub_cancel_left _ _
  have hda : Sector T 0 (D * A) := by
    apply Sector.of_left
    intro i hi
    apply scale_cancel a_ne
    rw [← Matrix.mul_smul, ← hat, ← hproj i hi, ← Matrix.mul_assoc, marker_idem]
  have hdb : Sector T 1 (D * B) := by
    apply Sector.of_right
    intro i hi
    apply scale_cancel b_ne
    rw [← Matrix.mul_smul, ← hbt, ← hproj i hi, Matrix.mul_sub, ← Matrix.mul_assoc, marker_idem,
      sub_self, smul_zero]
  obtain ⟨u,hu⟩ := hA.scalar hd hda
  obtain ⟨v,hv⟩ := hB.scalar hd hdb
  exact ⟨j,hj,u,v,hu,hv⟩

theorem projector_eigen {D : Operator (QubitBasis n)} {u : ℂ} (hD : D * D = D)
    (hA : A.conjTranspose * A = 1) (he : D * A = u • A) : u = 0 ∨ u = 1 := by
  have h : (u * u) • (1 : Operator Logical) = u • (1 : Operator Logical) := by
    calc
      _ = A.conjTranspose * (D * (D * A)) := by
        rw [he,Matrix.mul_smul,he,smul_smul,Matrix.mul_smul,hA]
      _ = _ := by rw [← Matrix.mul_assoc D,hD,he,Matrix.mul_smul,hA]
  have h' := congrArg (fun M : Operator Logical => M (0,0) (0,0)) h
  simp only [Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at h'
  exact (mul_eq_zero.mp (show u * (u-1) = 0 by rw [mul_sub,h',mul_one,sub_self])).imp_right
    sub_eq_zero.mp

theorem pull_idem {U : Operator (QubitBasis n)} (hu : IsUnitary U) (i : Fin n) :
    pull U i * pull U i = pull U i := by
  have hU : U * U.conjTranspose = 1 := hu.2
  unfold pull
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hU, Matrix.one_mul,
    Matrix.mul_assoc U.conjTranspose,← Matrix.mul_assoc (marker i), marker_idem, Matrix.mul_assoc]

theorem branch_invariant {c : NativeCircuit n (fun _ => 2) h} (hc : NativeCircuitAllowed q c)
    (hq : 1 ≤ q) (hA : Sector T 0 A) (hB : Sector T 1 B)
    (ha : A.conjTranspose * A = 1) (hb : B.conjTranspose * B = 1)
    (ht : T.Nonempty) (hsize : q^h * (Tᶜ.card + 1) < T.card)
    (htwo : q^h * 2 < T.card) (W : Operator Logical) (hW : W.conjTranspose * W = 1)
    (he : (nativeCircuitEval c).val * mix A B = mix A B * W) :
    (nativeCircuitEval c).val * A = A * W := by
  let U := (nativeCircuitEval c).val
  have hu : IsUnitary U := (nativeCircuitEval c).property
  have hU : U * U.conjTranspose = 1 := hu.2
  have hab := hA.orth hB ht
  have hba : B.conjTranspose * A = 0 := by
    simpa using congrArg conjTranspose hab
  let Y := U.conjTranspose * (a • (A * W))
  have hY (j : Fin n) (hj : j ∈ T) : pull U j * mix A B = Y := by
    have hw : U * mix A B = mix A B * W := he
    rw [pull,Matrix.mul_assoc,hw,Matrix.mul_assoc,← Matrix.mul_assoc (marker j), mix,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hA.left j hj,hB.right j hj,smul_zero,add_zero,
      Matrix.smul_mul]
  obtain ⟨j,hj,u,v,hua,hvb⟩ := pull_sectors hc hq hA hB ht hsize htwo hY
  have hij := pull_idem hu j
  have hu' := projector_eigen hij ha hua
  have hv' := projector_eigen hij hb hvb
  have hroot : mix A B = a • A + b • B := rfl
  have hn : (mix A B).conjTranspose * Y = (3/4 : ℂ) • (1 : Operator Logical) := by
    change (mix A B).conjTranspose * (U.conjTranspose * (a • (A * W))) = _
    have hw : U * mix A B = mix A B * W := he
    rw [← Matrix.mul_assoc,← conjTranspose_mul,hw,conjTranspose_mul,Matrix.mul_assoc,
      Matrix.mul_smul,← Matrix.mul_assoc (mix A B).conjTranspose,hroot,conjTranspose_add,
      Matrix.add_mul,conjTranspose_smul,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,ha,
      hba,smul_zero,add_zero,a_star,Matrix.smul_mul,Matrix.one_mul,smul_smul,a_sq,
      Matrix.mul_smul,hW]
  have hg := congrArg (fun X : Enc n => (mix A B).conjTranspose * X) (hY j hj)
  change (mix A B).conjTranspose * (pull U j * mix A B) = _ at hg
  rw [hn,hroot,Matrix.mul_add, Matrix.mul_smul,Matrix.mul_smul] at hg
  change pull U j * A = u • A at hua
  change pull U j * B = v • B at hvb
  rw [hua,hvb] at hg
  simp only [conjTranspose_add,conjTranspose_smul,a_star,b_star,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,ha,hb,hab,hba,smul_zero,zero_add,add_zero,smul_smul] at hg
  have hl := congrArg (fun M : Operator Logical => M (0,0) (0,0)) hg
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hl
  have hu1 : u = 1 := by
    rcases hu' with h0|h1
    · rcases hv' with hv|hv <;> norm_num [h0,hv,b_sq,b] at hl
    · exact h1
  have hv0 : v = 0 := by
    rcases hv' with hv|hv
    · exact hv
    · norm_num [hu1,hv,a_sq,b] at hl
  have hy : Y = a • A := by
    rw [← hY j hj,mix,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hua,hvb,hu1,hv0,
      one_smul,zero_smul,smul_zero,add_zero]
  apply scale_cancel a_ne
  change a • (U * A) = _
  rw [← Matrix.mul_smul,← hy]
  change U * (U.conjTranspose * (a • (A * W))) = _
  rw [← Matrix.mul_assoc,hU,Matrix.one_mul]

end CriticalDepth.Delayed
