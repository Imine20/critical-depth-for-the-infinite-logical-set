module

public import Depth.NewCSSPlant
public import Depth.CSSCircuitRigidity

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


variable {H J : Submodule CSSBit (BW n)} {p : BW n} {R : ℕ} {α : Type*}

def ParityOnly (p : BW n) (f : BW n → α) : Prop :=
  ∀ x y, dotProduct p x = dotProduct p y → f x = f y

/-- The only possible obstruction to a short projection is parity. -/
theorem parity_only_of_local (hshort : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R+1 → v = 0 ∨ v = p)
    {S : Finset (Fin n)} (hs : S.card ≤ R) {f : BW n → α} (hdep : DependsOn S f)
    (hinv : ∀ a ∈ H, ∀ x, f (x+a) = f x) : ParityOnly p f := by
  intro x y he
  let W : Submodule CSSBit (BW n) :=
    { carrier := {w | ∀ i ∈ S, w i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv i hi => by simp only [Pi.add_apply, hu i hi, hv i hi, add_zero]
      smul_mem' := fun c u hu i hi => by simp only [Pi.smul_apply, hu i hi, smul_zero] }
  have hm : x - y ∈ H ⊔ W := by
    rw [← cssOrthogonal_involutive (H ⊔ W), cssOrthogonal_mem]
    intro v hv
    rw [dotProduct_comm]
    have hvs : wordWeight v ≤ S.card := by
      apply wordWeight_le_of_supported
      intro i hi
      rw [← dotProduct_single_one v i]
      apply (cssOrthogonal_mem _ _).mp hv
      apply (show W ≤ H ⊔ W from le_sup_right)
      exact fun j hj => Pi.single_eq_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _
    have hvH : v ∈ cssOrthogonal H := fun z hz =>
      (cssOrthogonal_mem _ _).mp hv z ((show H ≤ H ⊔ W from le_sup_left) hz)
    rcases hshort v hvH (hvs.trans (hs.trans (Nat.le_succ _))) with rfl | rfl
    · exact zero_dotProduct _
    · rw [dotProduct_sub, he, sub_self]
  obtain ⟨a,ha,w,hw,haw⟩ := Submodule.mem_sup.mp hm
  refine (hdep x (y+a) ?_).trans (hinv a ha y)
  intro i hi
  have hi' := congrFun haw i
  rw [Pi.add_apply, show w i = 0 from hw i hi, add_zero, Pi.sub_apply] at hi'
  rw [Pi.add_apply, hi']
  abel

theorem ParityOnly.constant_of_eq {f : BW n → α} (hf : ParityOnly p f)
    {x y : BW n} (hne : dotProduct p x ≠ dotProduct p y) (he : f x = f y)
    (z : BW n) : f z = f 0 := by
  have aux (a : BW n) : f a = f x := by
    rcases (by decide : ∀ t b c : 𝔽, b ≠ c → t = b ∨ t = c)
      (dotProduct p a) _ _ hne with h | h
    · exact hf a x h
    · exact (hf a y h).trans he.symm
  exact (aux z).trans (aux 0).symm

theorem ParityOnly.constant_of_flip {f : BW n → α} (hf : ParityOnly p f)
    {i : Fin n} (hi : p i = 1) (he : ∀ x, f (x + Pi.single i 1) = f x) :
    ∀ x, f x = f 0 := by
  apply hf.constant_of_eq _ (he 0)
  rw [zero_add, dotProduct_single_one, hi, dotProduct_zero]
  exact one_ne_zero

theorem planted_nonzero_bit (hp : p ≠ 0) : ∃ i, p i = 1 := by
  by_contra! h
  apply hp
  funext i
  exact (by decide : ∀ t : 𝔽, t ≠ 1 → t = 0) (p i) (h i)

theorem bit_diff_constant (hp : p ≠ 0) (f : BW n → BW n)
    (hc : ∀ i, ParityOnly p (bitDifference f i)) :
    ∀ i x, bitDifference f i x = bitDifference f i 0 := by
  obtain ⟨i,hi⟩ := planted_nonzero_bit hp
  have he : ∀ x, bitDifference f i x = bitDifference f i 0 := by
    apply (hc i).constant_of_flip hi
    intro x
    simp only [bitDifference, add_assoc, ZModModule.add_self, add_zero]
    rw [add_comm]
  intro j
  apply (hc j).constant_of_flip hi
  intro x
  have h := (he (x + Pi.single j 1)).trans (he x).symm
  unfold bitDifference at *
  rw [add_right_comm x (Pi.single i 1)]
  apply sub_eq_zero.mp
  rw [ZModModule.sub_eq_add, add_add_add_comm, h, ZModModule.add_self]

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
