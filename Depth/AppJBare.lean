module

public import Depth.AppJGauge
public import Depth.AppJDistance

/-!
# Every nontrivial bare Pauli must meet every block in at least the block distance
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

variable {m : ℕ}

def protectedFlip : Operator (Fin 2) := fun i j => if i = j + 1 then 1 else 0

theorem logical_all_X (hm : Odd (m+1)) :
    logical hm (fun _ => xOp 1) =
      protectedFlip ⊗ₖ (1 : Operator (Gauge m)) := by
  let a : Word m := fun _ => 1
  have he (c : Fin 2) (g : Gauge m) : bits (c+1,g) = bits (c,g) + a := by
    have hbit : qubitBitEquiv (c+1) = qubitBitEquiv c + 1 := by decide +revert
    funext i
    simp only [bits,hbit,Pi.add_apply,a]
    abel
  ext ⟨b,g⟩ ⟨c,h⟩
  rw [logical_X_entry hm a,← he,Matrix.kronecker_apply,Matrix.one_apply]
  have hi : bits (b,g) = bits (c+1,h) ↔ (b,g) = (c+1,h) :=
    (bits_bijective hm).1.eq_iff
  simp only [hi]
  by_cases hbc : b = c+1 <;> by_cases hgh : g = h <;>
    simp [protectedFlip,hbc,hgh]

theorem all_X_action (hm : Odd (m+1)) (r : ℕ) :
    pauliMatrix 0 (X r (fun _ : Fin (m+1) => 1)) * V hm r =
      V hm r * (protectedFlip ⊗ₖ (1 : Operator (Gauge m))) := by
  rw [action_X,logical_all_X]

theorem protected_commutes (hm : Odd (m+1)) (r : ℕ)
    (p : Pattern ((m+1) * area r)) (W : Operator (Fin 2))
    (hw : pauliMatrix 0 p * V hm r = V hm r * (W ⊗ₖ (1 : Operator (Gauge m))))
    (U : Matrix.unitaryGroup (Register m (area r)) ℂ) (hu : U ∈ gauges hm r) :
    U.val * pauliMatrix 0 p = pauliMatrix 0 p * U.val := by
  obtain ⟨⟨a,t,he⟩,A,hA⟩ := (gaugeSystem hm r).2.1 U hu
  have hcomm : (U.val * pauliMatrix 0 p) * V hm r =
      (pauliMatrix 0 p * U.val) * V hm r := by
    calc
      _ = V hm r * (W ⊗ₖ A.val) := by
        rw [Matrix.mul_assoc,hw,← Matrix.mul_assoc,hA,Matrix.mul_assoc,
          ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_assoc,hA,← Matrix.mul_assoc,hw,Matrix.mul_assoc,
          ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hc := pauliMatrix_commute_or_anticommute a 0 t p
  rw [← he] at hc
  rcases hc with hc | hc
  · exact hc
  exfalso
  let D := pauliMatrix 0 p * U.val
  have hu' : IsUnitary D := isUnitary_mul (unphased_pauliMatrix_isUnitary p) ⟨U.2.1,U.2.2⟩
  have hi : (D * V hm r).conjTranspose * (D * V hm r) = 1 := by
    have hh : D.conjTranspose * D = 1 := hu'.1
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc D.conjTranspose,
      hh,Matrix.one_mul,V_iso]
  apply ReviewV2.isometric_matrix_ne_neg _ hi (0,0)
  rw [hc, Matrix.neg_mul] at hcomm
  exact hcomm.symm

theorem all_X_bare (hm : Odd (m+1)) (r : ℕ) :
    BareLogical (V hm r) (gauges hm r) (X r (fun _ : Fin (m+1) => 1)) := by
  refine ⟨protected_commutes hm r _ _ (all_X_action hm r),?_⟩
  rintro ⟨c,hc⟩
  apply odd_X_nongauge hm r _ (parity_const hm 1)
  refine ⟨c • (1 : Operator (Gauge m)), ?_⟩
  change (V hm r).conjTranspose * pauliMatrix 0 (X r (fun _ : Fin (m+1) => 1)) * V hm r = _
  rw [Matrix.mul_assoc,hc,Matrix.mul_smul,V_iso,Matrix.kronecker_smul,Matrix.one_kronecker_one]

/-- If a factor is scalar, a tensor acting on the protected subsystem alone
has zero off-diagonal entries. Comparing the two parity classes across that
factor then equates the diagonal entries. -/
theorem scalar_of_light_factor (hm : Odd (m+1))
    (T : Fin (m+1) → Operator B) (W : Operator (Fin 2))
    (h : logical hm T = W ⊗ₖ (1 : Operator (Gauge m)))
    (i : Fin (m+1)) (hs : IsScalar (T i)) : IsScalar W := by
  obtain ⟨z,hz⟩ := hs
  have val (a b : Fin 2) (g : Gauge m) :
      W a b = ∏ j, T j (label hm (a,g) j) (label hm (b,g) j) := by
    change _ = logical hm T (a,g) (b,g)
    rw [h,Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one]
  have hoff (a b : Fin 2) (hab : a ≠ b) : W a b = 0 := by
    rw [val a b 0]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hne : label hm (a,0) i ≠ label hm (b,0) i := by
      intro he
      have he' := congrArg shorLogicalEquiv he
      rw [label_bit,label_bit] at he'
      exact hab (qubitBitEquiv.injective (add_right_cancel
        (show qubitBitEquiv a + evenWord (m := m) 0 i =
          qubitBitEquiv b + evenWord (m := m) 0 i from he')))
    rw [hz,Matrix.smul_apply,Matrix.one_apply_ne hne,smul_zero]
  have hdiag : W 0 0 = W 1 1 := by
    obtain ⟨g,hg⟩ := label_step hm 0 i
    rw [val 0 0 0,val 1 1 g]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hi : j = i
    · subst j
      simp [hz]
    · have hj : label hm (1,g) j = label hm (0,0) j := by
        apply shorLogicalEquiv.injective
        rw [label_bit,label_bit,hg]
        simp [singleton,hi]
      rw [hj]
  refine ⟨W 0 0, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hoff 0 1 (by decide),hoff 1 0 (by decide),hdiag]

theorem bare_block_weight (hm : Odd (m+1)) (r : ℕ)
    (p : Pattern ((m+1) * area r)) (hp : BareLogical (V hm r) (gauges hm r) p)
    (i : Fin (m+1)) : r + 1 ≤ (pauliSupport (part p i)).card := by
  obtain ⟨W,hw,_,_,hn⟩ := centralizer_restriction (code hm r) (show 0 < 2^m by positivity) (gaugeSystem hm r) p hp
  have he : logical hm (fun j => (squareV r).conjTranspose *
        pauliMatrix 0 (part p j) * squareV r) = W ⊗ₖ (1 : Operator (Gauge m)) := by
    rw [← enc_comp]
    change (code hm r).encoding.conjTranspose * pauliMatrix 0 p * (code hm r).encoding = _
    rw [Matrix.mul_assoc,hw,← Matrix.mul_assoc,(code hm r).isometry,Matrix.one_mul]
  by_contra! h
  exact hn (scalar_of_light_factor hm _ W he i (small_block r _ h))

theorem bare_distance (hm : Odd (m+1)) (r : ℕ) :
    BareMinimum (V hm r) (gauges hm r) ((m+1)*(r+1)) := by
  refine ⟨?_,_,all_X_bare hm r,weight_all_X r m⟩
  intro p hp
  rw [weight_sum]
  calc
    _ = ∑ _i : Fin (m+1), (r+1) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => bare_block_weight hm r p hp i)

end CriticalDepth.AppendixJ
