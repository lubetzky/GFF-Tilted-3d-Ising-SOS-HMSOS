-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformFastJets
public import TiltedIsing.Impl.RG.TorusFirstTreesActualStencilRows
import TiltedIsing.Impl.RG.FirstIntegrationFastFourierMoments
import Mathlib.Tactic

/-! # Compact-weight fast row estimates (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Theorem 5.15 [`thm:torus-first-step`]) -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge Dimers RG
open scoped ENNReal

private theorem fastKernelMoments (D : TorusFirstStepCutoff) (A B : ℝ)
    (hjet : ∀ k ∈ momentumSquare, ∀ a b,
      ‖shellMultiPartial (firstIntegrationFastMultiplier D.cutoff) (a,b) k‖ ≤
        A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2) :
    (∀ x : HexCoord, ∀ n : ℕ, |(x.1 : ℝ)|^n * ‖firstIntegrationFastKernel D.cutoff x‖ ≤
      A*B^n*(Nat.factorial n : ℝ)^2) ∧
    (∀ x : HexCoord, ∀ n : ℕ, |(x.2 : ℝ)|^n * ‖firstIntegrationFastKernel D.cutoff x‖ ≤
      A*B^n*(Nat.factorial n : ℝ)^2) := by
  let cut := D.cutoff
  let f := firstIntegrationFastMultiplier cut
  have hd := D.insideFourierBoundary
  have hcont : ContinuousOn f momentumSquare :=
    fun k hk => (firstIntegrationFastMultiplier_contDiffAt cut k hk).continuousAt.continuousWithinAt
  constructor
  · intro x r
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hcont
      (fun n t z => infraredDirectionalJet (1,0) n f (t,z))
      (fun _ _ => rfl) _ (fun n z _ => firstIntegrationFast_boundary_jetX cut hd z n) A B _ x r
    · intro n z hz t ht
      have hF := (infraredDirectionalJet_contDiffAt (1,0) n
        (firstIntegrationFastMultiplier_contDiffAt cut (t,z) ⟨ht,hz⟩)).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    · intro n z hz t ht
      simpa only [infraredDirectionalJet_eq_partialX,shellMultiPartial,
        shellPartialYIterate,Nat.add_zero] using hjet (t,z) ⟨ht,hz⟩ n 0
  · intro x r
    have hswap : ContinuousOn (fun q => f q.swap) momentumSquare := by
      intro q hq
      exact ((firstIntegrationFastMultiplier_contDiffAt cut q.swap ⟨hq.2,hq.1⟩).continuousAt.comp
        continuous_swap.continuousAt).continuousWithinAt
    rw [show firstIntegrationFastKernel cut x =
      normalizedFourierInverse (fun q => f q.swap) (x.2,x.1) from
        (firstIntegration_normalizedInverse_swap _ x).symm]
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hswap
      (fun n t z => infraredDirectionalJet (0,1) n f (z,t))
      (fun _ _ => rfl) _ (fun n z _ => firstIntegrationFast_boundary_jetY cut hd z n) A B _ (x.2,x.1) r
    · intro n z hz t ht
      have hF := (infraredDirectionalJet_contDiffAt (0,1) n
        (firstIntegrationFastMultiplier_contDiffAt cut (z,t) ⟨hz,ht⟩)).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    · intro n z hz t ht
      simpa only [infraredDirectionalJet_eq_partialY,shellMultiPartial,
        shellPartialXIterate,Nat.zero_add] using hjet (z,t) ⟨hz,ht⟩ 0 n

private theorem kernelDecay {g : HexCoord → ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h₁ : ∀ x : HexCoord, ∀ n : ℕ, |(x.1 : ℝ)|^n * ‖g x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2)
    (h₂ : ∀ x : HexCoord, ∀ n : ℕ, |(x.2 : ℝ)|^n * ‖g x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2)
    (x : HexCoord) :
    ‖g x‖ ≤ 4*A*Real.exp (-((Real.log 4/4)/Real.sqrt (Real.sqrt 2*B)) *
      Real.sqrt (momentumNorm (x.1,x.2))) := by
  let t := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hm (n : ℕ) : |t|^n*‖g x‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2 := by
    rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
    · simpa only [t,max_eq_right h,abs_abs] using h₂ x n
    · simpa only [t,max_eq_left h,abs_abs] using h₁ x n
  have hb := firstIntegration_gevrey_decay_at (g x) t A B hA hB hm
  rw [abs_of_nonneg ht] at hb
  have hn : momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) ≤ Real.sqrt 2*t := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using
      momentumNorm_le_sqrt_two_mul_productNorm ((x.1 : ℝ),(x.2 : ℝ))
  have hs : Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ))/(Real.sqrt 2*B)) ≤ Real.sqrt (t/B) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt 2*B) hB).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn hB.le]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*A)
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_div (momentumNorm_nonneg _)] at hs
  have hlog : 0 ≤ Real.log 4 / 4 := by positivity
  convert neg_le_neg (mul_le_mul_of_nonneg_left hs hlog) using 1 <;> ring

/-- A common positive exponent and finite fast contraction row bound
work on every torus, including singular twists, for a compact liquid
weight family whose first-step radii have a common positive lower bound. -/
theorem witnessFirstStep_fastRows_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (d₀ : ℝ) (hd₀ : 0 < d₀) :
    ∃ r G : ℝ, 0 < r ∧ 0 < G ∧ ∀ w ∈ K, ∀ D : TorusFirstStepCutoff,
      D.cutoff.weights = w.toLiquidHoneycombWeights → d₀ ≤ D.cutoff.d.1 →
      D.profile = firstParametersProfile →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (s : ℝ), 0 ≤ s → s ≤ r →
      ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
        (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
          (torusFirstStepActualFastPhysicalValue D.cutoff y) x z) ≤ ENNReal.ofReal G := by
  obtain ⟨A,B,hA,hB,hjet⟩ := witnessFirstStep_fastMultiplier_jets_uniform K hK d₀ hd₀
  let c := (Real.log 4/4)/Real.sqrt (Real.sqrt 2*B)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M,hM,hbound⟩ := firstIntegrationExternalWeightedL1_le_of_decay c hc
  let G := 24 * Real.exp ((c/2) * Real.sqrt 2) * (M*(4*A)) + 1
  refine ⟨c/4,G,by positivity,by dsimp [G]; positivity,?_⟩
  intro w hw D hD hd hprof T y s hs hsr x
  have hprofile : FirstParametersUsesProfile D.cutoff firstParametersProfile :=
    hprof ▸ D.usesProfile
  obtain ⟨h₁,h₂⟩ := fastKernelMoments D A B (hjet w hw D.cutoff hD hd hprofile)
  have hmass := hbound 1 (4*A) (2*s) 0 (by norm_num) (by norm_num) (by positivity)
    (by rw [Real.sqrt_one, mul_one]; linarith)
    (firstIntegrationFastKernel D.cutoff) (by simpa only [c, one_pow, one_mul, mul_one] using kernelDecay hA hB h₁ h₂)
  have hmass' : firstStepPlanarWeightedNorm (2*s) (firstIntegrationFastKernel D.cutoff) ≤ M*(4*A) := by
    simpa only [firstStepPlanarWeightedNorm, firstIntegrationExternalWeightedL1, pow_zero, mul_one] using hmass.2
  have hexp : Real.exp (2*s*Real.sqrt 2) ≤ Real.exp ((c/2)*Real.sqrt 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left
    (torusFirstTrees_actualStencilEdge_row_le D y (2*s) (by positivity) hmass.1 x) bot_le).trans ?_
  calc
    _ = (24 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (2*s*Real.sqrt 2)) *
        ENNReal.ofReal (firstStepPlanarWeightedNorm (2*s) (firstIntegrationFastKernel D.cutoff)) := by ring
    _ ≤ (24 : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((c/2)*Real.sqrt 2)) * ENNReal.ofReal (M*(4*A)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp) bot_le)
        (ENNReal.ofReal_le_ofReal hmass') bot_le bot_le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [G]; linarith)

end TiltedIsing.Impl.Transfer
