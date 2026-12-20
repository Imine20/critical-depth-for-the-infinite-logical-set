module

public import Depth.NewCSSParity

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


variable {G : Type*} [CommGroup G]

private theorem plantedPhase_dependsOn {s : Finset (Fin n)} {u : BinaryWord (Fin n) → G}
    (h : DependsOn s u) (a : BinaryWord (Fin n)) :
    DependsOn s (phaseDifference a u) := by
  intro x y hxy
  have hAdd : ∀ i ∈ s, (x + a) i = (y + a) i := by
    intro i hi
    change x i + a i = y i + a i
    rw [hxy i hi]
  unfold phaseDifference
  rw [h (x + a) (y + a) hAdd, h x y hxy]

theorem mixed_parity_of_isolation
    (H L : Submodule (ZMod 2) (BinaryWord (Fin n))) (R : ℕ)
    (u : BinaryWord (Fin n) → G)
    (p : BW n) (hH : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R+1 → v=0 ∨ v=p) (hL : HasProjection L R)
    (hInv : ∀ a ∈ H, ∀ x ∈ L, phaseDifference a u x = 1)
    (hlocal : ∀ i j, i ≠ j → ∃ S : Finset (Fin n), S.card ≤ R ∧
      DependsOn S (mixedBitPhaseDifference u i j))
    (hisol : ∀ i j, i ≠ j → (∃ x, mixedBitPhaseDifference u i j x ≠ 1) →
      ∃ z ∈ L, ∃ z' ∈ L, i ∈ binaryWordSupport z ∧ j ∈ binaryWordSupport z' ∧
        ∀ k ∈ binaryWordSupport z, ∀ l ∈ binaryWordSupport z',
          (k ≠ i ∨ l ≠ j) → ∀ x, mixedBitPhaseDifference u k l x = 1) :
    ∀ i j, i ≠ j → ParityOnly p (mixedBitPhaseDifference u i j) := by
  classical
  intro i j hij
  by_cases hNZ : ∃ x, mixedBitPhaseDifference u i j x ≠ 1
  · obtain ⟨S, hcard, hl⟩ := hlocal i j hij
    obtain ⟨z, hz, z', hz', hi, hj, hother⟩ := hisol i j hij hNZ
    apply parity_only_of_local hH hcard hl
    intro a ha x
    have hL' : ∀ v ∈ L, phaseDifference a (mixedBitPhaseDifference u i j) v = 1 := by
      intro v hv
      have hTrivial (k : (Fin n)) (hk : k ∈ binaryWordSupport z)
          (l : (Fin n)) (hl' : l ∈ binaryWordSupport z') (hn : k ≠ i ∨ l ≠ j) (y : BinaryWord (Fin n)) :
          mixedBitPhaseDifference (phaseDifference a u) k l y = 1 := by
        change phaseDifference (Pi.single k 1) (phaseDifference (Pi.single l 1) (phaseDifference a u)) y = 1
        have hcomm : phaseDifference (Pi.single l 1) (phaseDifference a u) =
            phaseDifference a (phaseDifference (Pi.single l 1) u) := by
          funext z
          exact phaseDifference_comm _ _ _ _
        rw [hcomm, phaseDifference_comm (Pi.single k 1) a]
        change phaseDifference a (mixedBitPhaseDifference u k l) y = 1
        simp [phaseDifference, hother k hk l hl' hn]
      have h := mixed_bitDifference_eq_one_of_isolating_words L (phaseDifference a u)
        (hInv a ha) z z' hz hz' i j hi hj hTrivial v hv
      change mixedBitPhaseDifference (phaseDifference a u) i j v = 1 at h
      change phaseDifference (Pi.single i 1) (phaseDifference (Pi.single j 1) (phaseDifference a u)) v = 1 at h
      have hcomm : phaseDifference (Pi.single j 1) (phaseDifference a u) =
          phaseDifference a (phaseDifference (Pi.single j 1) u) := by
        funext z
        exact phaseDifference_comm _ _ _ _
      rwa [hcomm, phaseDifference_comm (Pi.single i 1) a] at h
    obtain ⟨y, hy, hyx⟩ := hL S hcard x
    apply div_eq_one.mp
    exact ((plantedPhase_dependsOn hl a) y x hyx).symm.trans (hL' y hy)
  · push Not at hNZ
    intro x y _
    rw [hNZ x, hNZ y]

theorem mixed_parity_of_short_light_cones
    {b : ℕ} (H L : Submodule (ZMod 2) (BinaryWord (Fin n)))
    (B : Matrix (Fin b) (Fin n) (ZMod 2))
    (hRows : Function.Injective (fun a : Fin b → ZMod 2 => a ᵥ* B))
    (hKernel : ∀ x : BinaryWord (Fin n), B *ᵥ x = 0 → x ∈ L)
    (R T : ℕ) (hT₁ : R + 2 ≤ T) (hT₂ : 1 + (b + 1) * (R + 1) ≤ T)
    (hDist : ∀ w : BinaryWord (Fin n), w ≠ 0 → (∃ a : Fin b → ZMod 2, a ᵥ* B = w) →
      T < wordWeight w)
    (u : BinaryWord (Fin n) → G)
    (p : BW n) (hH : ∀ v ∈ cssOrthogonal H, wordWeight v ≤ R+1 → v=0 ∨ v=p) (hL : HasProjection L R)
    (hInv : ∀ a ∈ H, ∀ x ∈ L, phaseDifference a u x = 1)
    (hLocal : ∀ i, ∃ S : Finset (Fin n), S.card ≤ R ∧ DependsOn S (bitPhaseDifference u i)) :
    ∀ i j, i ≠ j → ParityOnly p (mixedBitPhaseDifference u i j) := by
  classical
  have hg (i : (Fin n)) : (phaseNeighbors u i).card ≤ R := by
    obtain ⟨s, hs, hd⟩ := hLocal i
    exact (Finset.card_le_card (phaseNeighbors_le_of_dependence u i s hd)).trans hs
  apply mixed_parity_of_isolation H L R u p hH hL hInv
  · intro i j _
    obtain ⟨s, hs, hd⟩ := hLocal i
    exact ⟨s, hs, mixedBitPhaseDifference_dependsOn_first u i j s hd⟩
  · intro i j hij _
    obtain ⟨z, z', hz, hz', hi, hj, hd, he⟩ := exists_isolating_kernel_shifts
      B hRows T R hT₁ hT₂ hDist (phaseNeighbors u) hg (phaseNeighbors_symm u) i j hij
    refine ⟨z, hKernel z hz, z', hKernel z' hz', hi, hj, ?_⟩
    intro k hk l hl hn x
    by_contra hx
    have hkl : k ≠ l := fun h => Finset.disjoint_left.mp hd hk (h.symm ▸ hl)
    have hl' : l ∈ phaseNeighbors u k :=
      (phaseNeighbors_mem_iff u k l).mpr ⟨hkl, x, hx⟩
    obtain ⟨hk', hl''⟩ := he k hk l hl hl'
    exact hn.elim (fun h => h hk') (fun h => h hl'')


theorem all_mixed_equal (p : BW n) (u : BW n → G)
    (hp : ∀ i j, i ≠ j → ParityOnly p (mixedBitPhaseDifference u i j))
    {i j : Fin n} {x y : BW n} (hij : i ≠ j) (hi : p i = 1) (hj : p j = 1)
    (hxy : dotProduct p x ≠ dotProduct p y)
    (he : mixedBitPhaseDifference u i j x = mixedBitPhaseDifference u i j y) :
    ∀ k l, k ≠ l → ∀ z, mixedBitPhaseDifference u k l z = mixedBitPhaseDifference u k l 0 := by
  let g := mixedBitPhaseDifference u
  have step (a b : Fin n) (ha : p a = 1)
      (hab : ∀ z, g a b z = g a b 0) (k : Fin n) (hk : k ≠ b) :
      ∀ z, g k b z = g k b 0 := by
    apply (hp k b hk).constant_of_flip ha
    intro z
    apply div_eq_one.mp
    change phaseDifference (Pi.single a 1) (phaseDifference (Pi.single k 1)
      (bitPhaseDifference u b)) z = 1
    rw [phaseDifference_comm]
    change g a b (z + Pi.single k 1) / g a b z = 1
    rw [hab, hab z]
    simp
  have hcol := step i j hi ((hp i j hij).constant_of_eq hxy he)
  intro k l hkl
  by_cases h : l = j
  · subst l
    exact hcol k hkl
  apply step j l hj _ k hkl
  intro z
  dsimp only [g]
  rw [mixedBitPhaseDifference_comm u j l z, mixedBitPhaseDifference_comm u j l 0]
  exact hcol l h z

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
