module

public import Depth.CSSRandomRigidity
public import Depth.CSSUpperSaturationFamily
public import Depth.UniformCSS

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


/-! Uniform bounds for all d with d ceil(log₂ d) ≤ M. -/
def newCut (a b R : ℕ) := max (R*(a+1)) ((b+1)*(R+1)+R)

structure Scale (n a b R E : ℕ) : Prop where
  arity : 1 ≤ R
  bits : 1 ≤ E
  card : n ≤ 2^E
  dim : a+b < n
  codim : 2*n ≤ 5*(n-a-b)
  x : 5 ≤ a
  z : 5 ≤ b
  low : R+2 ≤ n
  shell : newCut a b R + 1 ≤ n
  dualX : E*(R+2)+5 ≤ a
  dualZ : E*(R*(a+1)+1)+5 ≤ b
  primalX : E*(R*(a+1)+1)+a+5 ≤ n-1
  primalZ : E*(newCut a b R+1)+b+5 ≤ n-a
  linear : 2*(a*a+a) ≤ n
  rank : 20*(2*E*(R+1+2)+E+5) ≤ a

theorem scale_of_small (a R E : ℕ) (hR : 1 ≤ R) (hE : 1 ≤ E)
    (hcard : a*(a*a) ≤ 2^E) (ht : 128*E*(R+3) ≤ a) :
    Scale (a*(a*a)) a (a*a) R E := by
  have hER : E ≤ E * R := by simpa using Nat.mul_le_mul_left E hR
  have hRE : R ≤ E * R := by simpa using Nat.mul_le_mul_right R hE
  rw [Nat.mul_assoc, Nat.mul_add,mul_comm E 3] at ht
  have ha : 128 ≤ a := by omega
  have ha2 : 128*a ≤ a*a := Nat.mul_le_mul_right _ ha
  have ha3 : 128*(a*a) ≤ a*(a*a) := Nat.mul_le_mul_right _ ha
  have hsmall : 128*(E*(R+3)) ≤ a := by rw [Nat.mul_add,mul_comm E 3]; exact ht
  have hW : 128*(E*(R*(a+1)+1)) ≤ a*(a+1) := by
    calc
      _ ≤ 128*(E*((R+3)*(a+1))) := by gcongr; nlinarith
      _ = 128*(E*(R+3))*(a+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsmall
  rw [Nat.mul_add a a 1,mul_one] at hW
  have hT : newCut a (a*a) R+1 ≤ (R+3)*(a*a+2) := by
    unfold newCut
    rw [← max_add_add_right]
    apply max_le
    · have hle : a+1 ≤ a*a+2 := by omega
      have := Nat.mul_le_mul_left R hle
      nlinarith
    · nlinarith
  have hT' : 128*(E*(newCut a (a*a) R+1)) ≤ a*(a*a+2) := by
    calc
      _ ≤ 128*(E*((R+3)*(a*a+2))) := by gcongr
      _ = 128*(E*(R+3))*(a*a+2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsmall
  rw [Nat.mul_add a (a*a) 2,mul_comm a 2] at hT'
  have htl : newCut a (a*a) R + 1 ≤ E*(newCut a (a*a) R + 1) := by
    simpa using Nat.mul_le_mul_right (newCut a (a*a) R + 1) hE
  have hR2 : E*(R+2) = E*R + 2*E := by ring
  have hR3 : 2*E*(R+1+2) = 2*(E*R + 3*E) := by ring
  constructor <;> omega

theorem square_le_two_pow (l : ℕ) (hl : 4 ≤ l) : l^2 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ (2:ℕ)]; nlinarith

theorem scale_for_paper {M d : ℕ} (hM : 16384 ≤ Nat.clog 2 M)
    (hd : 2 ≤ d) (hdM : d * Nat.clog 2 d ≤ M) :
    Scale (M^6) (M^2) (M^4) (d^2) (6*Nat.clog 2 M) := by
  let l := Nat.clog 2 M
  have hdl := Nat.clog_pos (by decide : 1 < (2:ℕ)) (by omega : 1 < d)
  have hdm : d ≤ M := (Nat.le_mul_of_pos_right _ hdl).trans hdM
  have hmp : 1 < M := by omega
  have hL : 16384 ≤ l := hM
  have hk : l^2 ≤ 2*M := by
    apply (square_le_two_pow l (by omega)).trans
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hmp
    exact (show 2^l = 2 * 2^(l-1) from by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ l)]).le.trans
      (Nat.mul_le_mul_left 2 h.le)
  have hscale : d^2*(4096*l) ≤ M^2 := by
    by_cases h : d^2 ≤ M
    · have hl : 4096*l ≤ M := by nlinarith
      exact (Nat.mul_le_mul h hl).trans_eq (pow_two M).symm
    · have hl : l ≤ 2*Nat.clog 2 d := by
        apply Nat.clog_le_of_le_pow
        rw [Nat.mul_comm, pow_mul]
        exact (le_of_not_ge h).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) d) 2)
      have hpow : 4096*l ≤ (Nat.clog 2 d)^2 := by
        have h8 : 8192 ≤ Nat.clog 2 d := by omega
        nlinarith
      apply (Nat.mul_le_mul_left (d^2) hpow).trans
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hdM 2
  have hcard : (M^2)*(M^2*M^2) ≤ 2^(6*l) := by
    rw [Nat.mul_comm 6,pow_mul]
    exact (show (M^2)*(M^2*M^2) = M^6 by ring).le.trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) M) 6)
  have hR : 3 ≤ d^2 := by nlinarith
  have ht : 128*(6*l)*(d^2+3) ≤ M^2 := by
    apply le_trans _ hscale
    calc
      _ ≤ 128*(6*l)*(2*d^2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by nlinarith [Nat.zero_le (d^2*l)]
  have hs := scale_of_small (M^2) (d^2) (6*l) (by omega) (by omega) hcard ht
  rwa [show M^2*M^2=M^4 by ring,show M^2*M^4=M^6 by ring] at hs

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
