module

public import Depth.CSSPhaseRigidity
public import Depth.CSSPlantedHyperplane

@[expose] public section

set_option maxHeartbeats 3000000

/-!
# Sign rigidity in the presence of a short dual word

Sparse symmetric exclusion now gives only vanishing on the check space.
Every nonzero row is then the planted dual word. A pair of inputs with
opposite planted parities and the same bit difference forces one of the
corresponding rows to vanish. Symmetry propagates this to every row.
-/

open scoped BigOperators Matrix

namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces

noncomputable section

open Matrix
open CriticalDepth.Manuscript20261114.CSSCode

namespace PlantedSign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  by_cases h : a = 0
  · exact Or.inl h
  · have hv := a.val_lt
    have hn : a.val ≠ 0 := fun hz => h ((ZMod.val_eq_zero a).mp hz)
    exact Or.inr ((ZMod.val_eq_one (by decide) a).mp (by omega))

private theorem sign_mul (a b : ZMod 2) :
    binaryPhaseSign (a + b) = binaryPhaseSign a * binaryPhaseSign b := by
  rcases bit_cases a with rfl | rfl
  · simp
  rcases bit_cases b with rfl | rfl
  · simp
  rw [show (1 + 1 : ZMod 2) = 0 by decide, binaryPhaseSign_zero, binaryPhaseSign_one]
  apply Units.ext
  simp [Units.val_mul]

omit [Fintype ι] in
private theorem sign_prod (s : Finset ι) (a : ι → ZMod 2) :
    binaryPhaseSign (∑ j ∈ s, a j) = ∏ j ∈ s, binaryPhaseSign (a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_mul, ih]

private theorem minus_one_ne_one :
    Units.mk0 (-1 : ℂ) (neg_ne_zero.mpr one_ne_zero) ≠ 1 := by
  intro h
  have hh : (-1 : ℂ) = 1 := congrArg (fun z : ℂˣ => (z : ℂ)) h
  norm_num at hh

private theorem sign_eq_one_iff (a : ZMod 2) : binaryPhaseSign a = 1 ↔ a = 0 := by
  rcases bit_cases a with rfl | rfl
  · simp
  · simp [binaryPhaseSign_one, minus_one_ne_one]

private theorem sign_of_square_eq_one (z : ℂˣ) (hz : z * z = 1) :
    ∃ a : ZMod 2, z = binaryPhaseSign a := by
  have hc : (z : ℂ) * (z : ℂ) = 1 := congrArg (fun z : ℂˣ => (z : ℂ)) hz
  rcases mul_self_eq_one_iff.mp hc with hp | hn
  · exact ⟨0, by rw [binaryPhaseSign_zero]; exact Units.ext hp⟩
  · exact ⟨1, by rw [binaryPhaseSign_one]; exact Units.ext hn⟩

private theorem shifted_factor_is_sign_of_sign_diagonal (u : BinaryWord ι → ℂˣ)
    (d : ι → ZMod 2)
    (hd : ∀ i, (bitPhaseDifference u i 0)⁻¹ * (bitPhaseDifference u i 0)⁻¹ = binaryPhaseSign (d i))
    (a : BinaryWord ι) (i : ι) :
    phaseLinearFactor u a i = binaryPhaseSign (((mixedPhaseMatrix u + Matrix.diagonal d) *ᵥ a) i) := by
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, sign_mul]
  unfold phaseLinearFactor
  rcases bit_cases (a i) with hai | hai
  · simp [hai]
  · simp [hai, hd, mul_comm]

private theorem coordinatePhase_eq_sign_dot (v x : BinaryWord ι) :
    coordinatePhase (fun i => binaryPhaseSign (v i)) x = binaryPhaseSign (dotProduct v x) := by
  unfold coordinatePhase
  rw [← sign_prod]
  congr 1
  unfold dotProduct
  calc
    _ = ∑ i ∈ binaryWordSupport x, v i * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hxi := (bit_cases (x i)).resolve_left (Finset.mem_filter.mp hi).2
      rw [hxi, mul_one]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      have hxi : x i = 0 := by simpa [binaryWordSupport] using h
      rw [hxi, mul_zero]

/-- The reference coordinate in the shift formula can always be cleared
by flipping it. A trivial difference stays trivial under that flip. -/
private theorem factor_eq_one_of_equal_difference (u : BinaryWord ι → ℂˣ)
    (hMixed : ∀ i j, i ≠ j → ∀ x, mixedBitPhaseDifference u i j x =
      mixedBitPhaseDifference u i j 0)
    (i : ι) (x y : BinaryWord ι)
    (he : bitPhaseDifference u i x = bitPhaseDifference u i y) :
    phaseLinearFactor u (x+y) i = 1 := by
  have hx : phaseDifference (e i) (phaseDifference (x+y) u) x = 1 := by
    rw [phaseDifference_comm]
    change bitPhaseDifference u i (x + (x+y)) / bitPhaseDifference u i x = 1
    rw [← add_assoc, ZModModule.add_self, zero_add, div_eq_one]
    exact he.symm
  rcases bit_cases (x i) with hi | hi
  · rw [← shifted_phase_coordinate_factor u hMixed (x+y) i x hi]
    exact hx
  · have hxi : (x + e i) i = 0 := by
      rw [Pi.add_apply, hi, show e i i = 1 by simp [e], ZModModule.add_self]
    have h := phaseDifference_add (e i) (e i) (phaseDifference (x+y) u) x
    rw [ZModModule.add_self, phaseDifference_zero, hx, one_mul] at h
    rw [← shifted_phase_coordinate_factor u hMixed (x+y) i (x + e i) hxi]
    exact h.symm

private theorem planted_matrix_zero {n R : ℕ}
    (H : Submodule (ZMod 2) (BW n)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hSymm : Q.IsSymm)
    (hWeight : ∀ i, wordWeight (fun j => Q i j) ≤ R + 1)
    (hKill : ∀ a ∈ H, Q *ᵥ a = 0) (planted : BW n)
    (hShort : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R + 1 → v = 0 ∨ v = planted)
    (i : Fin n) (x y : BW n) (hi : planted i = 1)
    (hParity : dotProduct planted x ≠ dotProduct planted y)
    (hCross : (Q *ᵥ (x+y)) i = 0) : Q = 0 := by
  have hRows (j : Fin n) : Q j = 0 ∨ Q j = planted := by
    apply hShort _ _ (hWeight j)
    intro a ha
    exact congrFun (hKill a ha) j
  have hi0 : Q i = 0 := by
    refine (hRows i).resolve_right fun he => hParity ?_
    change dotProduct (Q i) (x+y) = 0 at hCross
    rw [he, dotProduct_add] at hCross
    exact add_right_cancel (hCross.trans (ZModModule.add_self _).symm)
  ext j k
  rcases hRows j with hj | hj
  · exact congrFun hj k
  · have h0 : Q j i = 0 := (hSymm.apply i j).trans (congrFun hi0 j)
    rw [hj, hi] at h0
    exact (one_ne_zero h0).elim

end PlantedSign

open PlantedSign

/-- Single-coordinate projection and a basis of the Z checks supply the
linear signs. A parity-crossing witness excludes the planted quadratic. -/
theorem phase_is_Pauli_of_planted_exclusion_of_check_rows {n R b : ℕ}
    (H J : Submodule (ZMod 2) (BinaryWord (Fin n))) (u : BinaryWord (Fin n) → ℂˣ)
    (hMixed : ∀ i j, i ≠ j → ∀ x, mixedBitPhaseDifference u i j x =
      mixedBitPhaseDifference u i j 0)
    (hLocal : ∀ i, wordWeight (fun j => mixedPhaseMatrix u i j) ≤ R)
    (hShift : ∀ a ∈ H, ∀ x ∈ cssOrthogonal J, phaseDifference a u x = 1)
    (hH : HasProjection H 1)
    (B : Matrix (Fin b) (Fin n) (ZMod 2))
    (hRows : Function.Injective (fun a : Fin b → ZMod 2 => a ᵥ* B))
    (hBasis : ∀ w : BinaryWord (Fin n), w ∈ J ↔ ∃ a : Fin b → ZMod 2, a ᵥ* B = w)
    (hDist : ∀ w ∈ J, w ≠ 0 → b + 1 < wordWeight w)
    (hExclude : ∀ Q : Matrix (Fin n) (Fin n) (ZMod 2), Q.IsSymm →
      (∀ i, wordWeight (fun j => Q i j) ≤ R + 1) →
      (∀ a ∈ H, Q *ᵥ a ∈ J) → ∀ a ∈ H, Q *ᵥ a = 0)
    (planted : BW n)
    (hShort : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R + 1 → v = 0 ∨ v = planted)
    (hCross : ∃ i : Fin n, ∃ x y : BW n, planted i = 1 ∧
      dotProduct planted x ≠ dotProduct planted y ∧
      bitPhaseDifference u i x = bitPhaseDifference u i y) :
    ∃ p : BinaryWord (Fin n), ∀ x, u x = u 0 * binaryPhaseSign (dotProduct p x) := by
  have hSingle := exists_check_with_bit_one H hH
  have hOverlap := exists_allowed_words_single_intersection_of_check_rows J B hRows hBasis hDist
  classical
  have hTriv (a : BinaryWord (Fin n)) (ha : a ∈ H) (x : BinaryWord (Fin n))
      (hx : x ∈ cssOrthogonal J) : coordinatePhase (phaseLinearFactor u a) x = 1 := by
    have hh := shifted_phase_eq_coordinate_product u hMixed a x
    rw [hShift a ha x hx, hShift a ha 0 (Submodule.zero_mem _), one_mul] at hh
    exact hh.symm
  have hSquare (a : BinaryWord (Fin n)) (ha : a ∈ H) (i : Fin n) :
      phaseLinearFactor u a i * phaseLinearFactor u a i = 1 := by
    obtain ⟨z, z', hz, hz', hp⟩ := hOverlap i
    exact coordinatePhase_square_eq_one_of_single_intersection _ _ (fun x hx => hTriv a ha x hx)
      z z' hz hz' i hp
  have hd (i : Fin n) : ∃ j : ZMod 2,
      (bitPhaseDifference u i 0)⁻¹ * (bitPhaseDifference u i 0)⁻¹ = binaryPhaseSign j := by
    obtain ⟨a, ha, hai⟩ := hSingle i
    apply sign_of_square_eq_one
    calc
      _ = (phaseLinearFactor u a i * phaseLinearFactor u a i) *
          (binaryPhaseSign ((mixedPhaseMatrix u *ᵥ a) i) *
            binaryPhaseSign ((mixedPhaseMatrix u *ᵥ a) i))⁻¹ := by
        have hs : binaryPhaseSign ((mixedPhaseMatrix u *ᵥ a) i) *
            binaryPhaseSign ((mixedPhaseMatrix u *ᵥ a) i) = 1 := by
          rw [← sign_mul, ZModModule.add_self, binaryPhaseSign_zero]
        rw [hs, inv_one, mul_one]
        simp only [phaseLinearFactor, hai, one_ne_zero, ite_false]
        let w := (bitPhaseDifference u i 0)⁻¹ * (bitPhaseDifference u i 0)⁻¹
        let s := binaryPhaseSign ((mixedPhaseMatrix u *ᵥ a) i)
        change w * w = (w * s) * (w * s)
        have he : (w * s) * (w * s) = (w * w) * (s * s) := by ac_rfl
        rw [he, show s * s = 1 from hs, mul_one]
      _ = 1 := by
        rw [hSquare a ha i, ← sign_mul, ZModModule.add_self, binaryPhaseSign_zero, inv_one, one_mul]
  choose d hdiag using hd
  let Q := mixedPhaseMatrix u + Matrix.diagonal d
  have hQsymm : Q.IsSymm := by
    change (mixedPhaseMatrix u + Matrix.diagonal d)ᵀ = _
    rw [Matrix.transpose_add, (show (mixedPhaseMatrix u)ᵀ = _ from mixedPhaseMatrix_isSymm u),
      Matrix.diagonal_transpose]
  have hQweight (i : Fin n) : wordWeight (fun j => Q i j) ≤ R + 1 := by
    have hincl : (Finset.univ.filter fun j => Q i j ≠ 0) ⊆
        insert i (Finset.univ.filter fun j => mixedPhaseMatrix u i j ≠ 0) := by
      intro j hj
      by_cases hij : j = i
      · exact Finset.mem_insert.mpr (Or.inl hij)
      · have hj' := (Finset.mem_filter.mp hj).2
        change mixedPhaseMatrix u i j + Matrix.diagonal d i j ≠ 0 at hj'
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), add_zero] at hj'
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    have hCard : (Finset.univ.filter fun j => mixedPhaseMatrix u i j ≠ 0).card =
        wordWeight (fun j => mixedPhaseMatrix u i j) := by
      unfold wordWeight
      congr 1
      ext j
      simp
    have hCardQ : (Finset.univ.filter fun j => Q i j ≠ 0).card =
        wordWeight (fun j => Q i j) := by
      unfold wordWeight
      congr 1
      ext j
      simp
    rw [← hCardQ]
    exact (Finset.card_le_card hincl).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (hCard.trans_le (hLocal i)) 1))
  have hQcheck (a : BinaryWord (Fin n)) (ha : a ∈ H) : Q *ᵥ a ∈ J := by
    rw [← cssOrthogonal_involutive J]
    intro x hx
    have h := hTriv a ha x hx
    have hfun : phaseLinearFactor u a = fun i => binaryPhaseSign ((Q *ᵥ a) i) := by
      funext i
      exact shifted_factor_is_sign_of_sign_diagonal u d hdiag a i
    rw [hfun] at h
    rw [coordinatePhase_eq_sign_dot] at h
    exact (sign_eq_one_iff _).mp h
  have hQzero : Q = 0 := by
    obtain ⟨i, x, y, hi, hp, he⟩ := hCross
    apply planted_matrix_zero H Q hQsymm hQweight (hExclude Q hQsymm hQweight hQcheck)
      planted hShort i x y hi hp
    apply (sign_eq_one_iff _).mp
    exact (shifted_factor_is_sign_of_sign_diagonal u d hdiag (x+y) i).symm.trans
      (factor_eq_one_of_equal_difference u hMixed i x y he)
  have hd0 (i : Fin n) : d i = 0 := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i i) hQzero
    simpa [Q, Matrix.diagonal_apply_eq] using h
  have hQ0 : mixedPhaseMatrix u = 0 := by
    ext i j
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i j) hQzero
    by_cases he : i = j
    · subst j
      simp
    · simpa [Q, Matrix.diagonal_apply_ne _ he] using h
  have heta (i : Fin n) : ∃ p : ZMod 2, bitPhaseDifference u i 0 = binaryPhaseSign p := by
    apply sign_of_square_eq_one
    have h := hdiag i
    rw [hd0 i, binaryPhaseSign_zero, ← mul_inv, inv_eq_one] at h
    exact h
  choose p hp using heta
  refine ⟨p, fun x => ?_⟩
  rw [phase_eq_quadratic_parity u hMixed x, hQ0]
  have hpoly : quadraticPhaseParity (0 : Matrix (Fin n) (Fin n) (ZMod 2)) x = 0 := by
    simp [quadraticPhaseParity]
  rw [hpoly, binaryPhaseSign_zero, mul_one]
  simp_rw [hp]
  rw [← coordinatePhase, coordinatePhase_eq_sign_dot]

end
end CriticalDepth.Manuscript20261114.CSSCheckSpaces
