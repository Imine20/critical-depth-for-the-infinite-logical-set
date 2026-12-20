module

public import Depth.NewCSSCircuit
public import Depth.CSSCodeStabilizerElements

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000

open CriticalDepth.Manuscript CriticalDepth.FaultShorSaturation
open CriticalDepth.Arithmetic CriticalDepth.FaultNativeModel CriticalDepth.FaultDepthArithmetic
open CriticalDepth.FaultSupportPreserving CriticalDepth.PauliGroup
open scoped ENat

/-- The encoding range is the joint fixed space of pure X and pure Z checks. -/
def IsCSSCode {n k : ℕ} (C : Code n (fun _ => 2) (2^k) 1) : Prop :=
  ∃ H J : Submodule (ZMod 2) (Fin n → ZMod 2),
    (∀ x ∈ H, ∀ z ∈ J, dotProduct x z = 0) ∧
    Set.range (fun v => C.encoding.mulVec v) =
      {v | (∀ x ∈ H, (pauliMatrix 0 (fun i => if x i = 0 then .I else .X)).mulVec v = v) ∧
        ∀ z ∈ J, (pauliMatrix 0 (fun i => if z i = 0 then .I else .Z)).mulVec v = v}

/-- Equality on every physical input, including vectors outside the code. -/
def PhysicalPauli {n K : ℕ} (C : Code n (fun _ => 2) K 1) (q h : ℕ) : Prop :=
  ∀ (L : Layers n q), L.length ≤ h → ∀ W, Implements C (layerSequenceEval L) W →
    ∃ (a : ℂ) (P : Fin n → SinglePauli), star a * a = 1 ∧
      layerSequenceEval L = a • pauliMatrix 0 P

theorem physical_is_CSS (H J : Submodule CSSBit (BW n)) (hc : H ≤ cssOrthogonal J) :
    IsCSSCode (physicalCSSCode H J hc) := by
  refine ⟨H,J,fun x hx => (cssOrthogonal_mem _ _).mp (hc hx),?_⟩
  apply (cssEncoding_range_eq_stabilizer H J hc).trans
  ext v
  constructor
  · intro hv
    constructor
    · intro x hx
      obtain ⟨U,hU,he⟩ := exists_cssStabilizer_X H J x hx
      change (pauliMatrix 0 (cssXWord x)).mulVec v = v
      rw [← he]; exact hv U hU
    · intro z hz
      obtain ⟨U,hU,he⟩ := exists_cssStabilizer_Z H J z hz
      change (pauliMatrix 0 (cssZWord z)).mulVec v = v
      rw [← he]; exact hv U hU
  · rintro ⟨hX,hZ⟩ U hU
    obtain ⟨x,hx,z,hz,he⟩ := (cssStabilizer_mem_iff_XZ H J hc U).mp hU
    rw [he,← Matrix.mulVec_mulVec, show (pauliMatrix 0 (cssZWord z)).mulVec v = v from hZ z hz]
    exact hX x hx

theorem pauli_product_reduce (U : Operator (QubitBasis n))
    (x z : BW n) (c : ℂˣ) (hc : star (c : ℂ) * (c : ℂ) = 1)
    (he : U = (c : ℂ) • tensorEntries (fun i => (cssXWord x i).matrix * (cssZWord z i).matrix)) :
    ∃ (a : ℂ) (P : Fin n → SinglePauli), star a * a = 1 ∧ U = a • pauliMatrix 0 P := by
  rw [tensorEntries_mul, ← pauliMatrix_zero_eq_tensorEntries, ← pauliMatrix_zero_eq_tensorEntries] at he
  obtain ⟨r,P,hP⟩ := isPauli_mul (A := pauliMatrix 0 (cssXWord x)) (B := pauliMatrix 0 (cssZWord z))
    ⟨0,_,rfl⟩ ⟨0,_,rfl⟩
  refine ⟨(c : ℂ) * Complex.I ^ r.val,P,?_,?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star (c : ℂ)), hc, one_mul, i_pow_unit_modulus]
  · rw [he,hP,pauliMatrix_eq_phase_smul r P,smul_smul]

variable {H J : Submodule CSSBit (BW n)} {p : BW n} {d R : ℕ}

theorem PlantedChecks.actual (S : PlantedChecks H J p R) (hR : 1 ≤ R)
    (hd : 2 ≤ d) (hp : wordWeight p = d) (hw : d ≤ R+1) :
    HasActualDistance (physicalCSSCode H J S.compatible) d := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [wordWeight] at hp
    omega
  have hdual : ∀ v ∈ cssOrthogonal H, v ≠ 0 → d ≤ wordWeight v := by
    intro v hv hn
    by_contra! ht
    have he := (S.short v hv (ht.le.trans hw)).resolve_left hn
    rw [he,hp] at ht
    omega
  exact physicalCSSCode_hasActualDistance H J S.compatible hdual
    (fun w h hm => (hw.trans (S.weight_gap hR)).trans (S.zDualDistance w h hm).le)
    p S.planted (S.not_check hR hp0 (hp.le.trans hw)) hp

theorem planted_physical {q h : ℕ} (S : PlantedChecks H J p (d^2))
    (hd : 2 ≤ d) (hp : wordWeight p = d)
    (hq : 1 ≤ q) (hsmall : 2*q^ceilHalf h < d) :
    PhysicalPauli (physicalCSSCode H J S.compatible) q h := by
  obtain ⟨B,hRows,hB⟩ := exists_css_check_matrix J
  intro L hl W hW
  have hdepth : q ^ L.length ≤ d^2 := by
    calc
      _ ≤ q ^ (ceilHalf h * 2) := Nat.pow_le_pow_right hq (by unfold ceilHalf; omega)
      _ = (q ^ ceilHalf h)^2 := pow_mul _ _ _
      _ ≤ d^2 := Nat.pow_le_pow_left (by omega) _
  obtain ⟨x,z,c,hc,he⟩ := planted_exactCircuit_tensorPauli H J q (d^2) hq
    (by nlinarith) p S (by omega) (by rw [hp]; nlinarith) h (by rwa [hp]) B hRows hB L hl hdepth W hW
  exact pauli_product_reduce _ x z c hc he

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
