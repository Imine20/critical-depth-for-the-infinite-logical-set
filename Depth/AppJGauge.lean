module

public import Depth.AppJActions
public import Depth.AppJFixed

/-!
# The even logical Pauli masks generate the full matrix algebra of the gauge subsystem
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open Manuscript20261114.CSSCode

variable {m : ℕ}

def pairGenerators (m r : ℕ) :
    Set (Matrix.unitaryGroup (Register m (area r)) ℂ) :=
  {U | ∃ a : Word m, parity a = 0 ∧
    (U = unphasedPauliUnitary (X r a) ∨ U = unphasedPauliUnitary (Z r a))}

def gauges (hm : Odd (m+1)) (r : ℕ) : PauliGroupOn ((m+1) * area r) :=
  fixedPaulis (V hm r) ⊔ Subgroup.closure (pairGenerators m r)

theorem gauges_le (hm : Odd (m+1)) (r : ℕ) :
    gauges hm r ≤ gaugeBound (V hm r) := by
  apply sup_le (fixed_le_gaugeBound _)
  apply (Subgroup.closure_le (gaugeBound (V hm r))).mpr
  rintro U ⟨a,ha,rfl|rfl⟩
  · apply mem_gaugeBound (V_iso hm r) _ (shift a)
    rw [action_X,logical_X_even hm a ha]
  · apply mem_gaugeBound (V_iso hm r) _ (Matrix.diagonal (phase a))
    rw [action_Z,logical_Z_even hm a ha]

def acts (hm : Odd (m+1)) (r : ℕ) : Set (Operator (Gauge m)) :=
  {Z | ∃ U ∈ gauges hm r, U.val * V hm r = V hm r * ((1 : Operator (Fin 2)) ⊗ₖ Z)}

theorem shift_acts (hm : Odd (m+1)) (r : ℕ) (a : Word m) (ha : parity a = 0) :
    shift a ∈ acts hm r := by
  refine ⟨unphasedPauliUnitary (X r a), ?_, ?_⟩
  · exact (show Subgroup.closure (pairGenerators m r) ≤ gauges hm r from le_sup_right)
      (Subgroup.subset_closure ⟨a,ha,Or.inl rfl⟩)
  · change pauliMatrix 0 (X r a) * V hm r = _
    rw [action_X,logical_X_even hm a ha]

theorem phase_acts (hm : Odd (m+1)) (r : ℕ) (a : Word m) (ha : parity a = 0) :
    Matrix.diagonal (phase a) ∈ acts hm r := by
  refine ⟨unphasedPauliUnitary (Z r a), ?_, ?_⟩
  · exact (show Subgroup.closure (pairGenerators m r) ≤ gauges hm r from le_sup_right)
      (Subgroup.subset_closure ⟨a,ha,Or.inr rfl⟩)
  · change pauliMatrix 0 (Z r a) * V hm r = _
    rw [action_Z,logical_Z_even hm a ha]

theorem acts_mul {hm : Odd (m+1)} {r : ℕ} {D F : Operator (Gauge m)}
    (hd : D ∈ acts hm r) (hf : F ∈ Submodule.span ℂ (acts hm r)) :
    D * F ∈ Submodule.span ℂ (acts hm r) := by
  induction hf using Submodule.span_induction with
  | mem F h =>
    obtain ⟨U,hu,hU⟩ := hd
    obtain ⟨W,hw,hW⟩ := h
    apply Submodule.subset_span
    refine ⟨U * W,(gauges hm r).mul_mem hu hw,?_⟩
    change U.val * W.val * V hm r = _
    rw [Matrix.mul_assoc,hW,← Matrix.mul_assoc,hU,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  | zero => simp
  | add _ _ _ _ ih ih' => rw [Matrix.mul_add]; exact Submodule.add_mem _ ih ih'
  | smul c _ _ ih => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c ih

theorem phase_separates (hm : Odd (m+1)) {g h : Gauge m} (hne : g ≠ h) :
    ∃ a : Word m, parity a = 0 ∧ phase a g ≠ phase a h := by
  have hn : evenWord g ≠ evenWord h := fun he => hne (evenWord_inj he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let a : Word m := (fun _ => 1) + singleton i
  have ha : parity a = 0 := by
    unfold a
    rw [parity_add,parity_const hm,parity_singleton,twice]
  have hval (x : Gauge m) : phase a x = cssSign (evenWord x i) := by
    have he : (∑ j, a j * evenWord x j) = evenWord x i := by
      simp only [a,Pi.add_apply,add_mul,one_mul,Finset.sum_add_distrib]
      rw [show ∑ j, evenWord x j = 0 from parity_evenWord x]
      simp [singleton,ite_mul]
    rw [phase,he]
  refine ⟨a,ha,?_⟩
  rw [hval,hval]
  have hinj : Function.Injective cssSign := by
    intro u v huv
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) u with rfl | rfl <;>
      rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) v with rfl | rfl <;>
      norm_num [cssSign] at *
  exact fun he => hi (hinj he)

theorem coordinate_filter (hm : Odd (m+1)) (r : ℕ) (g : Gauge m)
    (s : Finset (Gauge m)) :
    ∃ f : Gauge m → ℂ, f g = 1 ∧ (∀ x ∈ s, x ≠ g → f x = 0) ∧
      Matrix.diagonal f ∈ Submodule.span ℂ (acts hm r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,rfl,by simp,Submodule.subset_span ?_⟩
    refine ⟨1, (gauges hm r).one_mem, ?_⟩
    change (1 : Operator (Register m (area r))) * V hm r = _
    rw [Matrix.one_mul,Matrix.diagonal_one,Matrix.one_kronecker_one,Matrix.mul_one]
  | @insert h s _ ih =>
    obtain ⟨f,hg,hz,hF⟩ := ih
    by_cases hgh : g = h
    · subst h
      exact ⟨f,hg,by
        intro x hx hne
        exact hz x ((Finset.mem_insert.mp hx).resolve_left hne) hne,hF⟩
    obtain ⟨a,ha,hne⟩ := phase_separates hm hgh
    let d := phase a
    let z := (d g - d h)⁻¹
    let f' := fun x => z * (d x * f x - d h * f x)
    refine ⟨f',?_,?_,?_⟩
    · have hh : d g - d h ≠ 0 := sub_ne_zero.mpr hne
      simp [f',z,hg,hh]
    · intro x hx hne'
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [f']
      · simp [f',hz x hx' hne']
    · have he : Matrix.diagonal f' = z •
          (Matrix.diagonal d * Matrix.diagonal f - d h • Matrix.diagonal f) := by
        ext x y
        by_cases hxy : x = y <;>
          simp [f',Matrix.diagonal_mul_diagonal,hxy]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (acts_mul (phase_acts hm r a ha) hF) (Submodule.smul_mem _ _ hF))

theorem unit_mem (hm : Odd (m+1)) (r : ℕ) (g h : Gauge m) :
    matrixUnit g h ∈ Submodule.span ℂ (acts hm r) := by
  obtain ⟨f,hf,hz,hf'⟩ := coordinate_filter hm r h Finset.univ
  let a := evenWord h + evenWord g
  have ha : parity a = 0 := by simp [a,parity_add,parity_evenWord]
  have he : matrixUnit g h = shift a * Matrix.diagonal f := by
    ext x y
    rw [Matrix.mul_diagonal]
    by_cases hy : y = h
    · subst y
      have he' : evenWord h + a = evenWord g := by
        rw [show a = _ from rfl,← add_assoc,word_twice,zero_add]
      have inj : evenWord x = evenWord g ↔ x = g := evenWord_inj.eq_iff
      simp [matrixUnit,shift,hf,he',inj]
    · simp [matrixUnit,hy,hz y (Finset.mem_univ y) hy]
  rw [he]
  exact acts_mul (shift_acts hm r a ha) hf'

theorem gaugeSystem (hm : Odd (m+1)) (r : ℕ) :
    GaugeSystem (V hm r) (gauges hm r) := by
  refine ⟨⟨fixedPaulis (V hm r),le_sup_left,?_⟩,fun _ h => gauges_le hm r h,?_⟩
  · exact product_fixed hm (physicalShorCode (columns := r) 0)
      (physicalShorCode_isStabilizer 0)
  · change Submodule.span ℂ (acts hm r) = ⊤
    apply top_unique
    intro A _
    rw [matrix_eq_sum_matrixUnits A]
    apply Submodule.sum_mem
    intro g _
    apply Submodule.sum_mem
    intro h _
    exact Submodule.smul_mem _ _ (unit_mem hm r g h)

end CriticalDepth.AppendixJ
