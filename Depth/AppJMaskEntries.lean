module

public import Depth.AppJActions

/-!
# Logical Pauli entries in the original block coordinates
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

open Manuscript20261114.CSSCode

variable {m : ℕ}

def coord (hm : Odd (m+1)) : Word m ≃ Joint m := (Equiv.ofBijective bits (bits_bijective hm)).symm

theorem bits_coord (hm : Odd (m+1)) (a : Word m) : bits (coord hm a) = a :=
  (Equiv.ofBijective bits (bits_bijective hm)).apply_symm_apply _

def lx (hm : Odd (m+1)) (a : Word m) := logical hm (fun i => xOp (a i))
def lz (hm : Odd (m+1)) (a : Word m) := logical hm (fun i => zOp (a i))

theorem sign_inj : Function.Injective cssSign := by
  intro u v huv
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) u with rfl | rfl <;>
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) v with rfl | rfl <;>
    norm_num [cssSign] at *

theorem plus_self (a b : Word m) : a+b+b = a := by rw [add_assoc,word_twice,add_zero]

theorem lx_entry (hm : Odd (m+1)) (a x y : Word m) :
    lx hm a (coord hm x) (coord hm y) = if x = y+a then 1 else 0 := by
  classical
  rw [lx,logical_X_entry,bits_coord,bits_coord]

theorem mul_lx (hm : Odd (m+1)) (W : Operator (Joint m)) (a x y : Word m) :
    (W * lx hm a) (coord hm x) (coord hm y) = W (coord hm x) (coord hm (y+a)) := by
  rw [Matrix.mul_apply,← (coord hm).sum_comp]
  simp [lx_entry,mul_ite]

theorem lx_mul (hm : Odd (m+1)) (W : Operator (Joint m)) (a x y : Word m) :
    (lx hm a * W) (coord hm x) (coord hm y) = W (coord hm (x+a)) (coord hm y) := by
  rw [Matrix.mul_apply,← (coord hm).sum_comp,Finset.sum_eq_single (x+a)]
  · simp [lx_entry,plus_self]
  · intro j _ h
    have hn : x ≠ j+a := fun he => h (by rw [he,plus_self])
    simp [lx_entry,hn]
  · simp

theorem mul_lz (hm : Odd (m+1)) (W : Operator (Joint m)) (a x y : Word m) :
    (W * lz hm a) (coord hm x) (coord hm y) =
      W (coord hm x) (coord hm y) * cssSign (dotProduct a y) := by
  rw [lz,logical_Z_diag,Matrix.mul_diagonal,bits_coord]
  rfl

theorem lz_mul (hm : Odd (m+1)) (W : Operator (Joint m)) (a x y : Word m) :
    (lz hm a * W) (coord hm x) (coord hm y) =
      cssSign (dotProduct a x) * W (coord hm x) (coord hm y) := by
  rw [lz,logical_Z_diag,Matrix.diagonal_mul,bits_coord]
  rfl

theorem dot_singleton (x : Word m) (i : Fin (m+1)) : dotProduct (singleton i) x = x i := by
  simp [singleton,dotProduct,ite_mul]

theorem dot_singleton_right (x : Word m) (i : Fin (m+1)) : dotProduct x (singleton i) = x i := by
  simp [singleton,dotProduct,mul_ite]

theorem dot_ones (x : Word m) : dotProduct (fun _ => (1 : Bit)) x = parity x := by
  simp [dotProduct,parity]

/-- The signs of the single-block translations determine the whole character. -/
theorem character_of_coordinates (f : Word m → ℂ) (b : Word m)
    (hf : ∀ i y, f (y + singleton i) = cssSign (b i) * f y) (x : Word m) :
    f x = f 0 * cssSign (dotProduct b x) := by
  let d (i : Fin (m+1)) : Word m := x i • singleton i
  have hs : ∑ i, d i = x := by
    funext i
    simp [d,Finset.sum_apply,singleton,mul_ite]
  have aux (s : Finset (Fin (m+1))) :
      f (∑ i ∈ s, d i) = f 0 * cssSign (dotProduct b (∑ i ∈ s, d i)) := by
    induction s using Finset.induction_on with
    | empty => simp [cssSign]
    | @insert i s h ih =>
      rw [Finset.sum_insert h]
      rcases (by decide : ∀ t : Bit, t = 0 ∨ t = 1) (x i) with he | he
      · rw [show d i = 0 by simp [d,he],zero_add,ih]
      · rw [show d i = singleton i by simp [d,he],add_comm,hf,ih,dotProduct_add,
          dot_singleton_right,cssSign_add]
        ring
  rw [← hs]
  exact aux _

end CriticalDepth.AppendixJ
