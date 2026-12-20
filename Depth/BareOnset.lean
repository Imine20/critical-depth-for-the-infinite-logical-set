module

public import Depth.GaugePauli
public import Depth.TraceDepth
public import Depth.BarePauliRotations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Onset at the bare distance

Restriction to the code sends the physical centralizer to the commutant
of the full gauge algebra. Each gauge block of a restricted operator is
therefore scalar. A minimum-weight nontrivial element supplies a circle
of rotations on the protected subsystem.
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript
open Matrix ReviewV2 Manuscript20261114
open scoped Kronecker ENat
set_option maxHeartbeats 1500000

variable {n K g d q : ℕ}

theorem gauge_commutant (hg : 1 ≤ g) (A : Operator (Fin K × Fin g))
    (h : ∀ Z : Operator (Fin g),
      A * ((1 : Operator (Fin K)) ⊗ₖ Z) = ((1 : Operator (Fin K)) ⊗ₖ Z) * A) :
    ∃ W : Operator (Fin K), A = W ⊗ₖ (1 : Operator (Fin g)) := by
  classical
  letI : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  have block (i j : Fin K) :
      IsScalar (fun u v : Fin g => A (i,u) (j,v)) := by
    apply scalar_of_commutes_all
    intro Z
    ext u v
    change (∑ x, A (i,u) (j,x) * Z x v) = ∑ x, Z u x * A (i,x) (j,v)
    have e := congrFun (congrFun (h Z) (i,u)) (j,v)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
      ite_mul] using e
  choose c hc using block
  refine ⟨fun i j => c i j, ?_⟩
  ext ⟨i,u⟩ ⟨j,v⟩
  exact congrFun (congrFun (hc i j) u) v

variable (C : Code n (fun _ => 2) K g) {G : PauliGroupOn n}

theorem centralizer_restriction (hg : 1 ≤ g) (hG : GaugeSystem C.encoding G)
    (p : Fin n → SinglePauli) (hb : BareLogical C.encoding G p) :
    ∃ W : Operator (Fin K), pauliMatrix 0 p * C.encoding =
      C.encoding * (W ⊗ₖ (1 : Operator (Fin g))) ∧
      star W = W ∧ W * W = 1 ∧ ¬ IsScalar W := by
  obtain ⟨S, hS, hfix⟩ := hG.1
  let P := pauliMatrix 0 p
  let V := C.encoding
  let A := V.conjTranspose * P * V
  have hp : P * V = V * A := code_preservation_of_stabilizer_commutation
    C S hfix P (fun U hu => hb.1 U (hS hu))
  have comm (Z : Operator (Fin g)) :
      A * ((1 : Operator (Fin K)) ⊗ₖ Z) = ((1 : Operator (Fin K)) ⊗ₖ Z) * A := by
    have hZ : Z ∈ Submodule.span ℂ {B : Operator (Fin g) | ∃ U ∈ G,
        U.val * V = V * ((1 : Operator (Fin K)) ⊗ₖ B)} := by
      unfold V
      rw [hG.2.2]
      trivial
    induction hZ using Submodule.span_induction with
    | mem B hmem =>
      obtain ⟨U, hu, hU⟩ := hmem
      let T := (1 : Operator (Fin K)) ⊗ₖ B
      have he : V * (A * T) = V * (T * A) := by
        have hc : U.val * P = P * U.val := hb.1 U hu
        calc
          V * (A * T) = P * (U.val * V) := by rw [← Matrix.mul_assoc, ← hp,
            Matrix.mul_assoc, hU]
          _ = U.val * (P * V) := by rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
          _ = V * (T * A) := by rw [hp, ← Matrix.mul_assoc, hU, Matrix.mul_assoc]
      have hV : V.conjTranspose * V = 1 := C.isometry
      simpa only [← Matrix.mul_assoc, hV, Matrix.one_mul] using
        congrArg (fun X => V.conjTranspose * X) he
    | zero => simp
    | add X Y _ _ ihx ihy => rw [kronecker_add, Matrix.mul_add, Matrix.add_mul, ihx, ihy]
    | smul z X _ ih => rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, ih]
  obtain ⟨W,hW⟩ := gauge_commutant hg A comm
  have enc : P * V = V * (W ⊗ₖ (1 : Operator (Fin g))) := hp.trans (by rw [hW])
  have inj (X Y : Operator (Fin K))
      (he : X ⊗ₖ (1 : Operator (Fin g)) = Y ⊗ₖ (1 : Operator (Fin g))) : X = Y := by
    let a : Fin g := ⟨0, by omega⟩
    ext i j
    simpa [Matrix.kronecker_apply] using congrFun (congrFun he (i,a)) (j,a)
  refine ⟨W, enc, ?_, ?_, ?_⟩
  · have hs : A.conjTranspose = A :=
      codeCompression_selfAdjoint C P (unphased_pauliMatrix_selfAdjoint p)
    rw [hW, conjTranspose_kronecker_operators, Matrix.conjTranspose_one] at hs
    exact inj _ _ hs
  · have hs : A * A = 1 := codeCompression_sq_of_preserving C P
      (unphased_pauliMatrix_sq p) hp
    rw [hW, ← Matrix.mul_kronecker_mul, one_mul] at hs
    exact inj _ _ (hs.trans Matrix.one_kronecker_one.symm)
  · rintro ⟨z,hz⟩
    apply hb.2
    refine ⟨z, ?_⟩
    change P * V = _
    rw [enc, hz, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.mul_smul,
      Matrix.mul_one]

/-- Finiteness uses a lower bound alone, even when dressed distance is one. -/
theorem bare_finite (hK : 2 ≤ K) (hg : 1 ≤ g) (hq : 2 ≤ q)
    (hG : GaugeSystem C.encoding G)
    (hm : ∀ p, BareLogical C.encoding G p → d ≤ (pauliSupport p).card)
    (h : ℕ) (hb : h < Arithmetic.criticalDepth q d) :
    (nativeLogicalImage C.encoding q h).Finite :=
  (nativeLogicalImage_finite_iff_legacy _ C.isometry q h).mpr
    (trace_budget_finite C (traceDetects_of_bare C hG hm) hK hg hq hb)

/-- The same depth gives both the first infinite image and a closed circle. -/
theorem bare_onset (hn : 1 ≤ n) (hK : 2 ≤ K) (hg : 1 ≤ g) (hq : 2 ≤ q)
    (hd : 2 ≤ d) (hG : GaugeSystem C.encoding G) (hm : BareMinimum C.encoding G d) :
    nativeCriticalDepth C.encoding q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
      ∃ S : Subgroup (PU (Fin K)), IsClosed (S : Set (PU (Fin K))) ∧ S ≠ ⊥ ∧
        Nonempty (Circle ≃ₜ* S) ∧ (S : Set (PU (Fin K))) ⊆
          nativeLogicalImage C.encoding q (Arithmetic.criticalDepth q d) := by
  obtain ⟨p, hb, hw⟩ := hm.2
  obtain ⟨W, he, hs, hsq, hns⟩ := centralizer_restriction C hg hG p hb
  have hpos : 1 ≤ Arithmetic.criticalDepth q d := by
    have := Arithmetic.clog_pos_of_two_le q d hq hd
    unfold Arithmetic.criticalDepth
    omega
  let S := circleRotationSubgroup W hs hsq
  let e : Circle ≃ₜ* S := circleRotationEquiv hs hsq hns
  have hsub : (S : Set (PU (Fin K))) ⊆
      nativeLogicalImage C.encoding q (Arithmetic.criticalDepth q d) := by
    have h := barePauli_circle_subset_nativeLogicalImage C hn q hq p W he hs hsq
    rwa [hw, max_eq_right hpos] at h
  refine ⟨?_, S, isClosed_circleRotationSubgroup hs hsq hns,
    circleRotationSubgroup_ne_bot hs hsq hns, ⟨e⟩, hsub⟩
  unfold nativeCriticalDepth
  apply le_antisymm
  · apply sInf_le
    refine ⟨_, hpos, rfl, ?_⟩
    have hf : (S : Set (PU (Fin K))).Infinite := by
      have hParam : Function.Injective (fun x : ℝ => Circle.exp (Real.arctan x)) := by
        intro x y hxy
        apply Real.arctan_injective
        have hbound : Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi := by
          linarith [Real.pi_pos]
        exact Circle.exp_injOn_Icc hbound
          (Set.Ioo_subset_Icc_self (Real.arctan_mem_Ioo x))
          (Set.Ioo_subset_Icc_self (Real.arctan_mem_Ioo y)) hxy
      letI : Infinite Circle := Infinite.of_injective _ hParam
      letI : Infinite S := Infinite.of_injective e e.injective
      exact Set.infinite_coe_iff.mp inferInstance
    exact hf.mono hsub
  · apply le_sInf
    rintro _ ⟨h, _, rfl, hi⟩
    apply ENat.natCast_le_natCast.mpr
    exact le_of_not_gt fun hb' => hi (bare_finite C hK hg hq hG hm.1 h hb')

end CriticalDepth.Manuscript
