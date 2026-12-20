module

public import Depth.SQHistories

/-!
# Simultaneous lower sharpness on a single square Shor code

The witness uses exactly h layers on the d² data qubits. It implements
the logical identity. The same circuit works for every independent
full-support law, even though the constants in the bounds may vary.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000

namespace CriticalDepth.FaultShorSaturation.Square

open CriticalDepth.Manuscript CriticalDepth.Arithmetic CriticalDepth.FaultDepthArithmetic

open CriticalDepth.FaultNativeModel CriticalDepth.IndependentFaultHistories
open CriticalDepth.ShorFaultWitnessAmbiguity
open Filter Set Asymptotics
open scoped ENat Topology BigOperators

variable {n q h c : ℕ}

private theorem power_isBigO {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (m : ℕ)
    (hf : ∀ᶠ p in 𝓝[>] (0 : ℝ), a * p ^ m ≤ f p) :
    (fun p : ℝ => p ^ m) =O[𝓝[>] (0 : ℝ)] f := by
  apply isBigO_iff.mpr
  refine ⟨a⁻¹, ?_⟩
  filter_upwards [hf,self_mem_nhdsWithin] with p hLower hp
  have hpPow : 0 ≤ p ^ m := pow_nonneg (show 0 < p from hp).le _
  have hnonneg : 0 ≤ f p := (mul_nonneg ha.le hpPow).trans hLower
  simp only [Real.norm_eq_abs, abs_of_nonneg hpPow, abs_of_nonneg hnonneg]
  have hMul := mul_le_mul_of_nonneg_left hLower (inv_nonneg.mpr ha.le)
  rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hMul

theorem saturation (r : Fin (c+1)) (hd : 2 ≤ c+1) (hq : 2 ≤ q) (hh : 1 ≤ h) :
    let C := physicalShorCode (columns := c) r
    perCodeExponent C q h = (lowerEnvelope q (c+1) h : ℕ∞) ∧
    ∃ L : Layers ((c+1)*(c+1)) q, L.length = h ∧ Implements C (layerSequenceEval L) 1 ∧
      ∀ μ : Law (fun i : Location L => FaultLabel i),
        circuitInfidelity C L μ =Θ[𝓝[>] (0 : ℝ)] fun p => p ^ lowerEnvelope q (c+1) h := by
  let C := physicalShorCode (columns := c) r
  let j : Fin (c+1) := 0
  have existsL : ∃ L : Layers ((c+1)*(c+1)) q, L.length = h ∧
      Implements C (layerSequenceEval L) 1 ∧ Pair L j (lowerEnvelope q (c+1) h) := by
    by_cases h1 : h = 1
    · subst h
      exact depth_one r j hd hq
    · exact depth_many r j hd hq (by omega)
  obtain ⟨L,hlen,himpl,x,y,A,hcx,hcy,hx,hy⟩ := existsL
  have hab := column_partition j A
  have hxy := distinct_of_X_mask_partition r j L x y _ _ hx hy hab
  have each (μ : Law (fun i : Location L => FaultLabel i)) :
      perCodeExponent C q h = (lowerEnvelope q (c+1) h : ℕ∞) ∧
      (circuitInfidelity C L μ =Θ[𝓝[>] (0 : ℝ)] fun p => p ^ lowerEnvelope q (c+1) h) := by
    let e : Experiment C q h := ⟨L,hlen.le,1,himpl,μ⟩
    obtain ⟨he,hu,a,ha,hl⟩ := physicalShorCode_saturates_of_X_mask_partition
      r le_rfl (by omega) e x y hxy _ _ j hx hy hab hcx hcy
    exact ⟨he,hu,power_isBigO ha _ hl⟩
  exact ⟨(each (uniformLaw L)).1,L,hlen,himpl,fun μ => (each μ).2⟩

/-- The common-parity condition specifies the square Shor encoding explicitly. -/
theorem square_shor_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : Code (d*d) (fun _ => 2) (2^1) 1,
      IsStabilizer C ∧ HasActualDistance C d ∧
      (∃ a : ℂ, a ≠ 0 ∧ ∀ x b, C.encoding x b =
        if ∀ i : Fin d, (∑ j : Fin d,
          if x (finProdFinEquiv (i,j)) = 0 then (0 : ZMod 2) else 1) =
          (if b.1 = 0 then 0 else 1) then a else 0) ∧
      ∀ q h : ℕ, 2 ≤ q → 1 ≤ h →
        perCodeExponent C q h = (lowerEnvelope q d h : ℕ∞) ∧
        ∃ L : Layers (d*d) q, L.length = h ∧ Implements C (layerSequenceEval L) 1 ∧
          ∀ μ : Law (fun i : Location L => FaultLabel i),
            circuitInfidelity C L μ =Θ[𝓝[>] (0 : ℝ)] fun p => p ^ lowerEnvelope q d h := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let r : Fin (c+1) := 0
  let C := physicalShorCode (columns := c) r
  refine ⟨C, physicalShorCode_isStabilizer r,physicalShorCode_hasActualDistance r le_rfl,
    ⟨shorAmplitude (c+1) c,?_,?_⟩,fun q h hq hh => saturation r hd hq hh⟩
  · intro hz
    have hs := shorAmplitude_square (c+1) c
    have hn : (parityWordCount (c+1) c : ℂ) ≠ 0 := by
      exact_mod_cast (parityWordCount_pos (c+1) c).ne'
    simp [hz] at hs
    exact hn hs.symm
  · intro x b
    change shorEncoding (c+1) c (shorBasisEquiv (c+1) (c+1) x) (shorLogicalEquiv b) = _
    unfold shorEncoding
    exact if_congr (parityWords_mem_iff _ _) rfl rfl

end CriticalDepth.FaultShorSaturation.Square
