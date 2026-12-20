module

public import Depth.AppKPad
public import Depth.AppKSeparation

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# Distance and nonstabilizerness of the weighted pair

Compression of a low-weight operator is the weighted sum of its two
compressions. A Pauli witnessing the smaller distance cannot preserve
the combined code, since its compression on the larger-distance branch
is scalar. On a stabilizer subspace a Pauli with nonscalar compression
would preserve the code.
-/

structure Branches (n : ℕ) where
  A : QCode n
  B : QCode n
  T : Finset (Fin n)
  ha : Sector T 0 A.encoding
  hb : Sector T 1 B.encoding
  ht : T.Nonempty

namespace Branches

variable {n r R : ℕ} (X : Branches n)

theorem orth : X.A.encoding.conjTranspose * X.B.encoding = 0 :=
  X.ha.orth X.hb X.ht

theorem orth' : X.B.encoding.conjTranspose * X.A.encoding = 0 := by
  simpa using congrArg conjTranspose X.orth

def code : QCode n where
  encoding := mix X.A.encoding X.B.encoding
  isometry := by
    simp only [mix,conjTranspose_add,conjTranspose_smul,a_star,b_star,Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul,Matrix.mul_smul,X.A.isometry,X.B.isometry,
      X.orth,X.orth',smul_zero,zero_add,add_zero,smul_smul,a_sq,b_sq]
    rw [← add_smul,show (3/4 : ℂ) + 1/4 = 1 by norm_num,one_smul]

theorem cross' {S : Finset (Fin n)} (P : Operator (QubitBasis n))
    (hs : SupportedOn P S) (hlt : S.card < X.T.card) :
    X.B.encoding.conjTranspose * P * X.A.encoding = 0 := by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,conjTranspose_zero]
    using congrArg conjTranspose (X.ha.cross X.hb _ hs.conjTranspose hlt)

theorem compress {S : Finset (Fin n)} (P : Operator (QubitBasis n))
    (hs : SupportedOn P S) (hlt : S.card < X.T.card) :
    X.code.encoding.conjTranspose * P * X.code.encoding =
      (3/4 : ℂ) • (X.A.encoding.conjTranspose * P * X.A.encoding) +
      (1/4 : ℂ) • (X.B.encoding.conjTranspose * P * X.B.encoding) := by
  simp only [code,mix,conjTranspose_add,conjTranspose_smul,a_star,b_star,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,X.ha.cross X.hb _ hs hlt,X.cross' P hs hlt,
    smul_zero,zero_add,add_zero,smul_smul,a_sq,b_sq]

theorem detects (ha : DetectsBelow X.A R) (hb : DetectsBelow X.B r)
    (hr : r < R) (ht : r < X.T.card) : DetectsBelow X.code r := by
  intro S h P hP
  obtain ⟨M,hM⟩ := ha S (h.trans hr) P hP
  obtain ⟨N,hN⟩ := hb S h P hP
  refine ⟨(3/4 : ℂ) • M + (1/4 : ℂ) • N, ?_⟩
  rw [X.compress P hP (h.trans ht),hM,hN,Matrix.kronecker_add,
    Matrix.kronecker_smul,Matrix.kronecker_smul]

theorem visible {S : Finset (Fin n)} (P : Operator (QubitBasis n))
    (hs : SupportedOn P S) (hlt : S.card < X.T.card) (hA : GaugeOnly X.A P)
    (hB : ¬ GaugeOnly X.B P) : ¬ GaugeOnly X.code P := by
  rintro ⟨M,hM⟩
  obtain ⟨N,hN⟩ := hA
  apply hB
  refine ⟨(4 : ℂ) • M + (-3 : ℂ) • N, ?_⟩
  rw [Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.kronecker_smul,← hM,← hN,
    X.compress P hs hlt]
  module

theorem preservation {S : Finset (Fin n)} (P : Operator (QubitBasis n))
    (hs : SupportedOn P S) (hlt : S.card < X.T.card)
    (he : P * X.code.encoding = X.code.encoding *
      (X.code.encoding.conjTranspose * P * X.code.encoding)) :
    X.A.encoding.conjTranspose * P * X.A.encoding =
      X.code.encoding.conjTranspose * P * X.code.encoding := by
  let W := X.code.encoding.conjTranspose * P * X.code.encoding
  have hw : X.A.encoding.conjTranspose * (P * X.code.encoding) =
      X.A.encoding.conjTranspose * (X.code.encoding * W) :=
    congrArg (fun M : Enc n => X.A.encoding.conjTranspose * M) he
  have henc : X.code.encoding = mix X.A.encoding X.B.encoding := rfl
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc X.A.encoding.conjTranspose X.code.encoding,
    henc,mix,Matrix.mul_add,Matrix.mul_smul, Matrix.mul_smul,X.ha.cross X.hb _ hs hlt,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,X.orth,X.A.isometry,smul_zero,add_zero,add_zero,
    Matrix.smul_mul, Matrix.one_mul] at hw
  simpa only [smul_smul,inv_mul_cancel₀ a_ne,one_smul] using
    congrArg (fun Z : Operator Logical => a⁻¹ • Z) hw

theorem distance_and_type (ha : DetectsBelow X.A R) (hb : HasActualDistance X.B r)
    (hr : r < R) (ht : r < X.T.card) :
    HasActualDistance X.code r ∧ ¬ IsStabilizer (k := 1) X.code := by
  obtain ⟨p,hp,hn⟩ := actualDistance_exists_nongauge_unphasedPauli X.B hb
  have hs := pauliMatrix_supportedOn_pauliSupport p
  have hA := ha _ (hp.trans_lt hr) _ hs
  have hlt := hp.trans_lt ht
  have hg := X.visible _ hs hlt hA hn
  refine ⟨⟨X.detects ha hb.1 hr ht, _,hp,_,hs,hg⟩,?_⟩
  rintro ⟨S,hP,hS⟩
  have hc := pauli_commutes_stabilizer_of_nongauge (k := 1) X.code S hP hS p hg
  have he := code_preservation_of_stabilizer_commutation X.code S hS _ hc
  obtain ⟨M,hM⟩ := hA
  exact hg ⟨M,(X.preservation _ hs hlt he).symm.trans hM⟩

theorem acts_together (P : Operator (QubitBasis n)) (W : Operator Logical)
    (ha : P * X.A.encoding = X.A.encoding * W)
    (hb : P * X.B.encoding = X.B.encoding * W) :
    P * X.code.encoding = X.code.encoding * W := by
  simp only [code,mix,Matrix.mul_add,Matrix.mul_smul,ha,hb,Matrix.add_mul,Matrix.smul_mul]

end Branches

end CriticalDepth.Delayed
