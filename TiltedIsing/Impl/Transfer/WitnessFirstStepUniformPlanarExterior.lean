-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalKernels
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # Uniform exterior estimates for the quantitative witness cutoff -/

public section
namespace TiltedIsing.Impl.Transfer

open RG Dimers Filter
open scoped ContDiff Topology

private theorem normalizedKasteleyn_iteratedFDeriv_le
    (w : LiquidHoneycombWeights) (p q : ℝ × ℝ) (hp : kasteleynSymbol w p = 0)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hq : ‖q‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (firstIntegrationNormalizedSymbol (kasteleynSymbol w) p d) q‖ ≤ 6 := by
  let μ := kasteleynSymbol w
  let H : ℝ × ℝ → ℂ := fun u => μ (p + d • u)
  have hμ : ContDiff ℝ ∞ μ := (kasteleynSymbol_isGevreyTwo w).1
  have hH : ContDiff ℝ ∞ H := hμ.comp (contDiff_const.add (contDiff_id.const_smul d))
  change ‖iteratedFDeriv ℝ n (fun u => (d : ℂ)⁻¹ • H u) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by simp)), norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, inv_mul_le_iff₀ hd]
    have hder (k : ℝ × ℝ) : ‖fderiv ℝ μ k‖ ≤ 3 := by
      rw [← norm_iteratedFDeriv_one]
      exact lastMode_kasteleynSymbol_iteratedFDeriv_le_three w 1 k
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun k _ => hμ.differentiable (by simp) k) (fun k _ => hder k)
      (Set.mem_univ p) (Set.mem_univ (p + d • q))
    change ‖μ (p + d • q) - μ p‖ ≤ 3 * ‖p + d • q - p‖ at h
    rw [show μ p = 0 from hp, sub_zero, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hd.le] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hq hd.le])
  | succ n =>
    rw [inv_mul_le_iff₀ hd]
    have h := (infrared_iteratedFDeriv_translate_scale_bound hμ p d hd (n+1) q).trans
      (mul_le_mul_of_nonneg_right (lastMode_kasteleynSymbol_iteratedFDeriv_le_three w (n+1)
        (p + d • q)) (pow_nonneg hd.le _))
    apply h.trans
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hd₁ (n := n)) hd.le]

private theorem witnessExterior_profile_jets
    {ζ : ℝ × ℝ → ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hζ : ContDiff ℝ ∞ ζ)
    (hjet : ∀ n q, ‖iteratedFDeriv ℝ n ζ q‖ ≤ A * B^n * (Nat.factorial n : ℝ)^2)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (w : LiquidHoneycombWeights) (p : ℝ × ℝ) (hp : kasteleynSymbol w p = 0)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (q : ℝ × ℝ) (a b : ℕ) :
    ‖shellMultiPartial (firstIntegrationBlackExternalProfile w ζ p d) (a,b) q‖ ≤
      (6 * A) * (2 * max B 1)^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  let f := firstIntegrationNormalizedSymbol (kasteleynSymbol w) p d
  have hf : ContDiff ℝ ∞ f :=
    firstIntegrationNormalizedSymbol_contDiff (kasteleynSymbol_isGevreyTwo w).1 p d
  have hB' : 1 ≤ max B 1 := le_max_right _ _
  by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) 2
  · apply shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hf.contDiffOn hζ.contDiffOn
      q (Set.mem_univ q) 6 A (max B 1) (by norm_num) hA.le (zero_le_one.trans hB')
    · intro i j
      refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn
        q (Set.mem_univ q) i j).trans ((normalizedKasteleyn_iteratedFDeriv_le w p q hp hd hd₁
          (by simpa using hq) (i+j)).trans ?_)
      have hpow := one_le_pow₀ hB' (n := i+j)
      have hfac : (1 : ℝ) ≤ Nat.factorial (i+j) := by exact_mod_cast Nat.factorial_pos (i+j)
      nlinarith [mul_le_mul hpow (show (1 : ℝ) ≤ (Nat.factorial (i+j) : ℝ)^2 by nlinarith)
        (by norm_num) (zero_le_one.trans hpow)]
    · intro i j
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hζ.contDiffOn
        q (Set.mem_univ q) i j).trans ((hjet (i+j) q).trans (by gcongr; exact le_max_left _ _))
  · have he : firstIntegrationBlackExternalProfile w ζ p d =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq] with u hu
      have hz : ζ u = 0 := by
        by_contra hn
        exact hu (hs hn)
      simp [firstIntegrationBlackExternalProfile, hz]
    have hz : shellMultiPartial (firstIntegrationBlackExternalProfile w ζ p d) (a,b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b he)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hz, norm_zero]
    positivity

private theorem witnessExterior_chart_weightedBounds
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ (w : LiquidHoneycombWeights) (p : ℝ × ℝ), kasteleynSymbol w p = 0 →
      ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      let g := fun x : ℤ × ℤ => shellInverseFourierInterpolation
        (firstIntegrationExternalChartSymbol w ζ d p j) (x.1,x.2)
      Summable (fun x => firstIntegrationSpatialWeight a x * ‖g x‖) ∧
        firstIntegrationExternalWeightedL1 a g ≤ C * d^(j : ℕ) := by
  obtain ⟨hsm, A, B, hA, hB, hjet⟩ := hζ
  let I := {i : LiquidHoneycombWeights × (ℝ × ℝ) × ℝ //
    kasteleynSymbol i.1 i.2.1 = 0 ∧ 0 < i.2.2 ∧ i.2.2 ≤ 1}
  let f (i : I × Fin 2) := if i.2 = 0 then ζ else
    firstIntegrationBlackExternalProfile i.1.val.1 ζ i.1.val.2.1 i.1.val.2.2
  have hfs (i : I × Fin 2) : ContDiff ℝ ∞ (f i) := by
    unfold f
    split
    · exact hsm
    · exact firstIntegrationBlackExternalProfile_contDiff _ hsm _ _
  have hss (i : I × Fin 2) : Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    unfold f
    split
    · exact hs
    · exact firstIntegrationBlackExternalProfile_support _ hs _ _
  have hjs (i : I × Fin 2) (q : ℝ × ℝ) (r t : ℕ) :
      ‖shellMultiPartial (f i) (r,t) q‖ ≤
        (6 * A) * (2 * max B 1)^(r+t) * (Nat.factorial (r+t) : ℝ)^2 := by
    unfold f
    split
    · refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
        (Set.mem_univ q) r t).trans ((hjet (r+t) q).trans ?_)
      have hB' : B ≤ 2 * max B 1 := by
        linarith [le_max_left B (1 : ℝ), le_max_right B (1 : ℝ)]
      gcongr
      linarith
    · exact witnessExterior_profile_jets hA hB hsm hjet hs _ _ i.1.property.1
        i.1.property.2.1 i.1.property.2.2 q r t
  obtain ⟨C, b, hC, hb, hbounds⟩ := firstIntegrationExternalProfile_bounds f hfs hss
    (show 0 < 6*A by positivity) (show 0 < 2 * max B 1 by positivity) hjs
  refine ⟨C, b, hC, hb, ?_⟩
  intro w p hp d hd hd₁ j a ha
  let i : I × Fin 2 := (⟨(w,p,d), hp, hd, hd₁⟩, j)
  have he : firstIntegrationExternalChartSymbol w ζ d p j =
      firstIntegrationRescaledSymbol (f i) d (j : ℕ) p := by
    fin_cases j
    · ext k
      simp [firstIntegrationExternalChartSymbol, f, i]
    · funext k
      change kasteleynSymbol w k ^ (1 : ℕ) * firstIntegrationRescaledSymbol ζ d 0 p k =
        firstIntegrationRescaledSymbol (firstIntegrationBlackExternalProfile w ζ p d) d 1 p k
      rw [pow_one]
      exact congrFun (firstIntegrationBlackExternalProfile_rescaled w ζ p d hd).symm k
  rw [he]
  exact (hbounds i d hd hd₁ (j : ℕ) p a ha).2

/-- All normalized liquid weights share a weighted exterior mass bound
for both actual external kernels in Step 1 of the proof of Proposition 5.12 [`st:first-external`]. The mass and exponent
are chosen before the weights, and the interior black column gains one
power of the cutoff radius. -/
theorem witnessFirstStep_planarExterior_uniform
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ M b : ℝ, 0 < M ∧ 0 < b ∧
      ∀ (w : LiquidHoneycombWeights) (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w ζ d j x‖) ∧
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ d j) ≤
        M * d^(j : ℕ) := by
  obtain ⟨C, b, hC, hb, hchart⟩ := witnessExterior_chart_weightedBounds hζ hs
  refine ⟨2*C, b, by positivity, hb, ?_⟩
  intro w d hd hd₁ j a ha
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  let g (p : ℝ × ℝ) (x : ℤ × ℤ) := shellInverseFourierInterpolation
    (firstIntegrationExternalChartSymbol w ζ d p j) (x.1,x.2)
  let mass (u : (ℤ × ℤ) → ℂ) (x : ℤ × ℤ) := firstIntegrationSpatialWeight a x * ‖u x‖
  obtain ⟨hplus, hplusBound⟩ := hchart w (liquidRootPlus w) (kasteleynSymbol_liquidRootPlus_zero w)
    d hd hd₁ j a ha
  obtain ⟨hminus, hminusBound⟩ := hchart w (liquidRootMinus w) (kasteleynSymbol_liquidRootMinus_zero w)
    d hd hd₁ j a ha
  change Summable (mass (g (liquidRootPlus w))) at hplus
  change Summable (mass (g (liquidRootMinus w))) at hminus
  have hmajor (x : ℤ × ℤ) : mass (firstIntegrationExternalKernel w ζ d j) x ≤
      mass (g (liquidRootPlus w)) x + mass (g (liquidRootMinus w)) x := by
    unfold mass
    rw [firstIntegrationExternalKernel_eq_add w hζ.1 hc d hd j, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (Real.exp_nonneg _)
  have hsum := (hplus.add hminus).of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg (firstIntegrationExternalKernel w ζ d j x))) hmajor
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' x, (mass (g (liquidRootPlus w)) x + mass (g (liquidRootMinus w)) x) :=
      hsum.tsum_le_tsum hmajor (hplus.add hminus)
    _ = firstIntegrationExternalWeightedL1 a (g (liquidRootPlus w)) +
        firstIntegrationExternalWeightedL1 a (g (liquidRootMinus w)) := hplus.tsum_add hminus
    _ ≤ _ := by
      change firstIntegrationExternalWeightedL1 a (g (liquidRootPlus w)) ≤ _ at hplusBound
      change firstIntegrationExternalWeightedL1 a (g (liquidRootMinus w)) ≤ _ at hminusBound
      linarith

end TiltedIsing.Impl.Transfer
