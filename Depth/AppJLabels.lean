module

public import Depth.ShorExactDistance
public import Depth.ShorPhysicalXLogical
public import Depth.BareOnset
public import Depth.FaultStabilizerTrace
public import Depth.CSSCodePauliChecks

/-!
# Parity coordinates on odd families of Shor blocks
-/

@[expose] public section
noncomputable section
namespace CriticalDepth.AppendixJ
open Matrix FaultShorSaturation Manuscript
open scoped Kronecker BigOperators ENat
set_option maxHeartbeats 2000000

abbrev Gauge (m : ℕ) := Fin (2^m)
abbrev Word (m : ℕ) := Fin (m+1) → Bit
abbrev Joint (m : ℕ) := Fin 2 × Gauge m
abbrev B := Fin 2 × Fin 1

variable {m : ℕ}

theorem twice (a : Bit) : a + a = 0 := by decide +revert

theorem word_twice (a : Word m) : a + a = 0 := by
  funext i
  exact twice (a i)

def parity (a : Word m) : Bit := ∑ i, a i

theorem parity_add (a b : Word m) : parity (a+b) = parity a + parity b := by
  simp [parity,Finset.sum_add_distrib]

theorem parity_const (hm : Odd (m+1)) (c : Bit) :
    parity (m := m) (fun _ => c) = c := by
  have hc : ((m+1 : ℕ) : Bit) = 1 := by
    obtain ⟨k,hk⟩ := hm
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      show (2 : Bit) = 0 by decide,zero_mul,zero_add]
  unfold parity
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc,one_mul]

def gaugeBits (m : ℕ) : Gauge m ≃ (Fin m → Bit) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    simp [Bit,ZMod.card])

/-- The first bit is the parity check on the remaining gauge coordinates. -/
def evenWord (g : Gauge m) : Word m :=
  Fin.cons (∑ j, gaugeBits m g j) (gaugeBits m g)

theorem parity_evenWord (g : Gauge m) : parity (evenWord g) = 0 := by
  simp [parity,evenWord,Fin.sum_univ_succ,twice]

theorem evenWord_inj : Function.Injective (evenWord (m := m)) := by
  intro g g' he
  apply (gaugeBits m).injective
  funext i
  simpa [evenWord] using congrFun he i.succ

theorem evenWord_exists (a : Word m) (ha : parity a = 0) :
    ∃ g, evenWord g = a := by
  let f := fun i : Fin m => a i.succ
  refine ⟨(gaugeBits m).symm f, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : a 0 + ∑ j, f j = 0 := by
      unfold parity at ha
      rw [Fin.sum_univ_succ] at ha
      exact ha
    simp only [evenWord,Equiv.apply_symm_apply,Fin.cons_zero]
    exact add_left_cancel (h.trans (twice (a 0)).symm)
  · simp [evenWord,f]

/-- The protected bit is the parity of the block logical bits. -/
def bits (u : Joint m) : Word m := fun i => qubitBitEquiv u.1 + evenWord u.2 i

theorem parity_bits (hm : Odd (m+1)) (u : Joint m) :
    parity (bits u) = qubitBitEquiv u.1 := by
  change parity ((fun _ => qubitBitEquiv u.1) + evenWord u.2) = _
  rw [parity_add,parity_const hm,parity_evenWord,add_zero]

theorem bits_bijective (hm : Odd (m+1)) : Function.Bijective (bits (m := m)) := by
  constructor
  · rintro ⟨b,g⟩ ⟨c,h⟩ he
    have hb : b = c := qubitBitEquiv.injective
      ((parity_bits hm (b,g)).symm.trans ((congrArg parity he).trans (parity_bits hm (c,h))))
    subst c
    have hg : g = h := evenWord_inj (funext fun i =>
      add_left_cancel (show qubitBitEquiv b + evenWord g i = qubitBitEquiv b + evenWord h i
        from congrFun he i))
    rw [hg]
  · intro a
    let b : Bit := parity a
    have h : parity ((fun _ => b) + a) = 0 := by
      rw [parity_add,parity_const hm]
      exact twice b
    obtain ⟨g,hg⟩ := evenWord_exists _ h
    refine ⟨(qubitBitEquiv.symm b,g), ?_⟩
    funext i
    simp [bits,hg,← add_assoc,twice]

def label (hm : Odd (m+1)) : Joint m ≃ (Fin (m+1) → B) :=
  (Equiv.ofBijective _ (bits_bijective hm)).trans
    (Equiv.piCongrRight (fun _ => shorLogicalEquiv.symm))

theorem label_bit (hm : Odd (m+1)) (u : Joint m) (i : Fin (m+1)) :
    shorLogicalEquiv (label hm u i) = bits u i :=
  shorLogicalEquiv.apply_symm_apply _

theorem label_ne (hm : Odd (m+1)) (g : Gauge m) (i : Fin (m+1)) :
    label hm (0,g) i ≠ label hm (1,g) i := by
  intro he
  have e := congrArg shorLogicalEquiv he
  rw [label_bit,label_bit] at e
  exact (by decide : qubitBitEquiv 0 ≠ qubitBitEquiv 1)
    (add_right_cancel (show qubitBitEquiv 0 + evenWord g i = qubitBitEquiv 1 + evenWord g i from e))

def singleton (i : Fin (m+1)) : Word m := fun j => if j = i then 1 else 0

theorem parity_singleton (i : Fin (m+1)) : parity (singleton i) = 1 := by
  simp [parity,singleton]

theorem label_step (hm : Odd (m+1)) (g : Gauge m) (i : Fin (m+1)) :
    ∃ h : Gauge m, bits (1,h) = bits (0,g) + singleton i := by
  obtain ⟨⟨b,h⟩,he⟩ := (bits_bijective hm).2 (bits (0,g) + singleton i)
  have hb : b = 1 := by
    apply qubitBitEquiv.injective
    have hh := congrArg parity he
    rw [parity_bits hm,parity_add,parity_bits hm,parity_singleton] at hh
    exact hh.trans (by decide : qubitBitEquiv 0 + 1 = qubitBitEquiv 1)
  subst b
  exact ⟨h,he⟩

end CriticalDepth.AppendixJ
