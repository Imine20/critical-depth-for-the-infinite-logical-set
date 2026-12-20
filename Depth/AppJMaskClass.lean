module

public import Depth.AppJMaskAction
public import Depth.AppJProtected

/-!
# Even gauge masks and constant bare masks
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open Manuscript20261114.CSSCode

variable {m r : ℕ} {hm : Odd (m+1)}
    {P : Operator (Register m (area r))} {a b : Word m}

theorem HasMask.unique (h : HasMask hm r P a b) {x y : Word m}
    (h' : HasMask hm r P x y) : a = x ∧ b = y := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,_,h'⟩ := h'
  have e : c • (lx hm a * lz hm b) = d • (lx hm x * lz hm y) := by
    simpa only [← Matrix.mul_assoc,V_iso,Matrix.one_mul] using
      congrArg (fun A => (V hm r).conjTranspose * A) (h.symm.trans h')
  have h₀ := congrFun (congrFun e (coord hm a)) (coord hm 0)
  rw [Matrix.smul_apply,Matrix.smul_apply,mul_lz,mul_lz,lx_entry,lx_entry] at h₀
  have hax : a = x := by
    by_contra hn
    simp [hn,cssSign,hc] at h₀
  subst x
  have hcd : c = d := by simpa [cssSign] using h₀
  subst d
  refine ⟨rfl,?_⟩
  funext i
  have hi := congrFun (congrFun e (coord hm (singleton i + a))) (coord hm (singleton i))
  simp only [Matrix.smul_apply,mul_lz,lx_entry,ite_true,one_mul,smul_eq_mul,
    dot_singleton_right] at hi
  exact sign_inj (mul_left_cancel₀ hc hi)

theorem HasMask.orthogonal (h : HasMask hm r P a b) (u : Word m)
    (hx : P * pauliMatrix 0 (X r u) = pauliMatrix 0 (X r u) * P)
    (hz : P * pauliMatrix 0 (Z r u) = pauliMatrix 0 (Z r u) * P) :
    dotProduct u a = 0 ∧ dotProduct u b = 0 := by
  obtain ⟨c,hc,h⟩ := h
  let T := lx hm a * lz hm b
  have hx' : T * lx hm u = lx hm u * T := by
    have e := restrict_commutation hm r h (action_X hm r u) (c := 1) (by rw [one_smul,hx])
    rw [one_smul,Matrix.smul_mul,Matrix.mul_smul] at e
    exact smul_right_injective _ hc e
  have hz' : T * lz hm u = lz hm u * T := by
    have e := restrict_commutation hm r h (action_Z hm r u) (c := 1) (by rw [one_smul,hz])
    rw [one_smul,Matrix.smul_mul,Matrix.mul_smul] at e
    exact smul_right_injective _ hc e
  constructor
  · have e := congrFun (congrFun hz' (coord hm a)) (coord hm 0)
    rw [mul_lz,lz_mul] at e
    unfold T at e
    rw [mul_lz,lx_entry] at e
    apply sign_inj
    simpa [show cssSign 0 = 1 by simp [cssSign]] using e.symm
  · have e := congrFun (congrFun hx' (coord hm (u+a))) (coord hm 0)
    rw [mul_lx,lx_mul,show u+a+u = a by rw [add_comm u a,plus_self],zero_add] at e
    unfold T at e
    rw [mul_lz,mul_lz,lx_entry,lx_entry] at e
    rw [dotProduct_comm]
    apply sign_inj
    simpa [show cssSign 0 = 1 by simp [cssSign]] using e

theorem gauge_masks (hm : Odd (m+1)) (r : ℕ) (a b : Word m) :
    (∃ U ∈ gauges hm r, HasMask hm r U.val a b) ↔ parity a = 0 ∧ parity b = 0 := by
  constructor
  · rintro ⟨U,hu,h⟩
    have e := h.orthogonal (fun _ => 1) ((all_X_bare hm r).1 U hu) ((all_Z_bare hm r).1 U hu)
    simpa only [dot_ones] using e
  · rintro ⟨ha,hb⟩
    have he : Subgroup.closure (pairGenerators m r) ≤ gauges hm r := le_sup_right
    refine ⟨unphasedPauliUnitary (X r a) * unphasedPauliUnitary (Z r b),
      (gauges hm r).mul_mem (he (Subgroup.subset_closure ⟨a,ha,Or.inl rfl⟩))
        (he (Subgroup.subset_closure ⟨b,hb,Or.inr rfl⟩)), 1, one_ne_zero, ?_⟩
    change pauliMatrix 0 (X r a) * pauliMatrix 0 (Z r b) * V hm r = _
    rw [one_smul,Matrix.mul_assoc,action_Z,← Matrix.mul_assoc,action_X,Matrix.mul_assoc]
    rfl

theorem central_masks (h : HasMask hm r P a b)
    (hp : ∀ U ∈ gauges hm r, U.val * P = P * U.val) :
    ∃ x y : Bit, a = (fun _ => x) ∧ b = (fun _ => y) := by
  have he : Subgroup.closure (pairGenerators m r) ≤ gauges hm r := le_sup_right
  have hconst (i : Fin (m+1)) : a i = a 0 ∧ b i = b 0 := by
    let u : Word m := singleton i + singleton 0
    have hu : parity u = 0 := by rw [parity_add,parity_singleton,parity_singleton,twice]
    have e := h.orthogonal u
      (hp _ (he (Subgroup.subset_closure ⟨u,hu,Or.inl rfl⟩))).symm
      (hp _ (he (Subgroup.subset_closure ⟨u,hu,Or.inr rfl⟩))).symm
    simp only [u,add_dotProduct,dot_singleton] at e
    exact ⟨add_right_cancel (e.1.trans (twice (a 0)).symm),
           add_right_cancel (e.2.trans (twice (b 0)).symm)⟩
  exact ⟨a 0,b 0,funext fun i => (hconst i).1,funext fun i => (hconst i).2⟩

theorem zero_mask_scalar (h : HasMask hm r P 0 0) : ∃ c : ℂ, P * V hm r = c • V hm r := by
  obtain ⟨c,_,h⟩ := h
  have hx : lx hm 0 = 1 := by
    ext u v
    simp only [lx,logical_X_entry,add_zero,(bits_bijective hm).1.eq_iff,Matrix.one_apply]
  have hz : lz hm 0 = 1 := by
    rw [lz,logical_Z_diag]
    simp [cssSign]
  exact ⟨c,by rw [h,hx,hz,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]⟩

/-- A bare logical has the same nonidentity Pauli on every block. -/
theorem bare_masks (hm : Odd (m+1)) (r : ℕ) (p : Pattern ((m+1)*area r))
    (hp : BareLogical (V hm r) (gauges hm r) p) :
    ∃ x y : Bit, (x ≠ 0 ∨ y ≠ 0) ∧ HasMask hm r (pauliMatrix 0 p) (fun _ => x) (fun _ => y) := by
  obtain ⟨a,b,h⟩ := classify_pauli hm r (pauliMatrix 0 p) ⟨0,_,rfl⟩
    (unphased_pauliMatrix_isUnitary p) (by
      rw [← block_stabilizer hm r]
      exact fun U h => hp.1 U ((show fixedPaulis (V hm r) ≤ gauges hm r from le_sup_left) h))
  obtain ⟨x,y,rfl,rfl⟩ := central_masks h hp.1
  refine ⟨x,y,?_,h⟩
  by_contra! e
  rw [e.1,e.2] at h
  exact hp.2 (zero_mask_scalar h)

end CriticalDepth.AppendixJ
