-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Analyticity of the ordinary causal shell along complex history paths -/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace TiltedIsing.Impl.RG

private theorem analyticOnNhd_integral_compact_of_hasDerivAt
    {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    {f df : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (U ×ˢ K))
    (hdf : ContinuousOn (fun p : ℂ × ℂ => df p.1 p.2) (U ×ˢ K))
    (hd : ∀ u ∈ U, ∀ q ∈ K, HasDerivAt (fun v => f v q) (df u q) u) :
    AnalyticOnNhd ℂ (fun u => ∫ q in K, f u q) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro u hu
  obtain ⟨r, hr, hdisc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hu)
  have slice (v : ℂ) : Continuous (fun q : ℂ => (v, q)) :=
    continuous_const.prodMk continuous_id
  have hm : ∀ v ∈ U, IntegrableOn (f v) K := fun v hv =>
    (hf.comp (slice v).continuousOn (fun q hq => ⟨hv, hq⟩)).integrableOn_compact hK
  have hdm : IntegrableOn (df u) K :=
    (hdf.comp (slice u).continuousOn (fun q hq => ⟨hu, hq⟩)).integrableOn_compact hK
  have hsub : closedBall u r ×ˢ K ⊆ U ×ˢ K := fun _ h => ⟨hdisc h.1, h.2⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall u r).prod hK).bddAbove_image (hdf.mono hsub).norm
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hmem : ∀ᶠ v in 𝓝 u, v ∈ U := hU.mem_nhds hu
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds u hr)
    (hmem.mono fun v hv => (hm v hv).aestronglyMeasurable)
    (hm u hu) hdm.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun q hq v hv =>
      hB ⟨(v, q), ⟨ball_subset_closedBall hv, hq⟩, rfl⟩)
    (integrable_const B)
    ((ae_restrict_mem hK.measurableSet).mono fun q hq v hv =>
      hd v (hdisc (ball_subset_closedBall hv)) q hq)).2.differentiableAt.differentiableWithinAt

/-- Both signed Fourier leg jets of the actual ordinary shell are
analytic along a holomorphic scalar-history path. The previous cumulative
normalization and current ratio may vary independently. The denominator
is tested only on the adapted annulus of this shell (Lemma 5.20 [`lem:running-curvature`]). -/
theorem criticalComplexOrdinaryPairing_analyticOnNhd_of_hasNonzeroDenominator
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (l m : JetLeg × (ℤ × ℤ)) {U : Set ℂ} (hU : IsOpen U)
    (Z z : ℂ → ℂ) (hZ : AnalyticOnNhd ℂ Z U) (hz : AnalyticOnNhd ℂ z U)
    (hZ₀ : ∀ u ∈ U, Z u ≠ 0)
    (hden : ∀ u ∈ U, ∀ w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      (1 + z u * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q +
        (localDispersion D.shell w q - linearDispersion D.shell w q) / Z u ≠ 0) :
    AnalyticOnNhd ℂ (fun u => (sourceRGShellPairing D
      (fun w => jetWickAdaptedRunningMultiplier D k w
        (fun q => 1 + z u * (adaptedInfraredCutoff D k q : ℂ)) (Z u) (1 + z u) false)).value l m) U := by
  classical
  change AnalyticOnNhd ℂ (fun u => jetKernelOneStepShellPairing
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (jetWickAdaptedRunningMultiplier D k w
      (fun q => 1 + z u * (adaptedInfraredCutoff D k q : ℂ)) (Z u) (1 + z u) false))) l m) U
  by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · let w := infraredLabelFlavor l.1.1
    let point (q : ℂ) : ℝ × ℝ := (q.re, q.im)
    let K := point ⁻¹' adaptedInfraredMomentumAnnulus D k
    have hp : Continuous point := Complex.continuous_re.prodMk Complex.continuous_im
    have hclosed : IsClosed K := by
      have he : Continuous (fun q => momentumNorm (D.A (point q))) :=
        (by fun_prop [momentumNorm] : Continuous momentumNorm).comp (D.A.continuous.comp hp)
      exact (isClosed_le continuous_const he).inter (isClosed_le he continuous_const)
    have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (jetWickAdaptedRadius D k)).of_isClosed_subset
      hclosed (fun q hq => mem_closedBall_zero_iff.mpr (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q hq))
    let cut (q : ℂ) := (adaptedInfraredShellCutoff D k (point q) : ℂ)
    let χ (q : ℂ) := (adaptedInfraredCutoff D k (point q) : ℂ)
    let L (q : ℂ) := linearDispersion D.shell w (point q)
    let E (q : ℂ) := localDispersion D.shell w (point q) - L q
    let a (q : ℂ) :=
      jetShellPhase (jetBlackLabel w) q (jetShellSite (l.2 - m.2)) *
      (jetLegMultiplier (jetBlackLabel w) l.1.2 (point q) *
        jetLegMultiplier (jetWhiteLabel w) m.1.2 (point q) *
          (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ))
    let den (u q : ℂ) := (1 + z u * χ q) * L q + E q / Z u
    let Dden (u q : ℂ) := deriv z u * χ q * L q - E q * deriv Z u / Z u ^ 2
    let f (u q : ℂ) := a q * ((1 + z u) * cut q / den u q)
    let df (u q : ℂ) := a q * ((deriv z u * cut q * den u q -
      (1 + z u) * cut q * Dden u q) / den u q ^ 2)
    have hχ₀ (j : ℕ) : Continuous (adaptedInfraredCutoff D j) := by
      unfold adaptedInfraredCutoff
      exact D.shell.chi_gevreyTwo.1.continuous.comp
        (D.A.continuous.comp (continuous_const_smul _))
    have hχ : Continuous χ := Complex.continuous_ofReal.comp ((hχ₀ k).comp hp)
    have hcut : Continuous cut := Complex.continuous_ofReal.comp (((hχ₀ k).sub (hχ₀ (k + 1))).comp hp)
    have hL : Continuous L := (D.shell.differential w).continuous.comp hp
    have hE : Continuous E :=
      ((D.shell.D_gevreyTwo.1.continuous.comp (continuous_const.add hp))).sub hL
    have ha : Continuous a := by
      simp only [a, jetShellPhase, jetLegMultiplier, Fin.prod_univ_two, jetMomentumCoordinate]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
      fun_prop
    have hN (p : ℂ × ℂ) (hp : p ∈ U ×ˢ K) : den p.1 p.2 ≠ 0 :=
      hden p.1 hp.1 w (point p.2) hp.2
    have pc {v : ℂ → ℂ} (hv : ContinuousOn v U) : ContinuousOn (fun p : ℂ × ℂ => v p.1) (U ×ˢ K) :=
      hv.comp continuous_fst.continuousOn (fun _ h => h.1)
    have qc {v : ℂ → ℂ} (hv : Continuous v) : ContinuousOn (fun p : ℂ × ℂ => v p.2) (U ×ˢ K) :=
      (hv.comp continuous_snd).continuousOn
    have hZc := pc hZ.continuousOn
    have hzc := pc hz.continuousOn
    have hZ' := pc hZ.deriv.continuousOn
    have hz' := pc hz.deriv.continuousOn
    have hcDen : ContinuousOn (fun p : ℂ × ℂ => den p.1 p.2) (U ×ˢ K) :=
      ((continuousOn_const.add (hzc.mul (qc hχ))).mul (qc hL)).add
        ((qc hE).div hZc (fun _ hp => hZ₀ _ hp.1))
    have hcDden : ContinuousOn (fun p : ℂ × ℂ => Dden p.1 p.2) (U ×ˢ K) :=
      ((hz'.mul (qc hχ)).mul (qc hL)).sub
        (((qc hE).mul hZ').div (hZc.pow 2) (fun p hp => pow_ne_zero 2 (hZ₀ p.1 hp.1)))
    have hcF : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (U ×ˢ K) :=
      (qc ha).mul (((continuousOn_const.add hzc).mul (qc hcut)).div hcDen hN)
    have hcDF : ContinuousOn (fun p : ℂ × ℂ => df p.1 p.2) (U ×ˢ K) :=
      (qc ha).mul ((((hz'.mul (qc hcut)).mul hcDen).sub
        (((continuousOn_const.add hzc).mul (qc hcut)).mul hcDden)).div
        (hcDen.pow 2) (fun p hp => pow_ne_zero 2 (hN p hp)))
    have hd (u : ℂ) (hu : u ∈ U) (q : ℂ) (hq : q ∈ K) :
        HasDerivAt (f · q) (df u q) u := by
      have huZ := (hZ u hu).differentiableAt.hasDerivAt
      have huz := (hz u hu).differentiableAt.hasDerivAt
      have hE' : HasDerivAt (fun v => E q / Z v) (-(E q * deriv Z u) / Z u ^ 2) u := by
        simpa only [Pi.div_def, zero_mul, zero_sub] using (hasDerivAt_const u (E q)).div huZ (hZ₀ u hu)
      have hden' : HasDerivAt (den · q) (Dden u q) u := by
        simpa only [den, Dden, Pi.add_def, neg_div, sub_eq_add_neg] using
          ((((huz.mul_const (χ q)).const_add 1).mul_const (L q)).add hE')
      exact (((huz.const_add 1).mul_const (cut q)).div hden' (hN (u, q) ⟨hu, hq⟩)).const_mul (a q)
    have hInt := analyticOnNhd_integral_compact_of_hasDerivAt hU hK hcF hcDF hd
    have heq (u : ℂ) : jetKernelOneStepShellPairing
        (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (jetWickAdaptedRunningMultiplier D k w
          (fun q => 1 + z u * (adaptedInfraredCutoff D k q : ℂ)) (Z u) (1 + z u) false))) l m =
        ∫ q in K, f u q := by
      simp only [jetKernelOneStepShellPairing, ite_eq_left h, jetShellMultiplierJets]
      calc
        _ = ∫ q, f u q := by
          apply integral_congr_ae
          filter_upwards with q
          simp only [w, f, a, cut, den, χ, L, E, point, jetWickAdaptedRunningMultiplier,
            Bool.false_eq_true, ite_false, jetShellInverseDensity, one_mul]
          ring
        _ = _ := by
          symm
          rw [← integral_indicator hK.measurableSet]
          congr 1
          funext q
          by_cases hq : q ∈ K
          · exact indicator_of_mem hq _
          · rw [indicator_of_notMem hq]
            have hc : cut q = 0 := by
              by_contra hc
              exact hq (jetAdaptedShell_quotient_G3 D k (fun _ => 1)
                (by simpa [cut] using hc))
            simp [f, hc]
    simpa only [heq] using hInt
  · simp only [jetKernelOneStepShellPairing, ite_eq_right h]
    exact fun _ _ => analyticAt_const

/-- The ordinary denominator stays nonzero on every adapted annulus
when the Taylor remainder has the quadratic bound at the outer scale
and the actual absorption ratios are within one half. -/
theorem criticalComplexOrdinaryDenominator_ne_zero_of_remainderBound
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hsmall : B * D.shell.dStar.val ≤ 1 / 8) (hz : ∀ i, ‖z i‖ ≤ 1 / 2)
    (k : ℕ) (w : Fin 2) (q : ℝ × ℝ) (hq : q ∈ adaptedInfraredMomentumAnnulus D k)
    (hE : ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
      B * infraredScale D.shell k ^ 2) :
    (1 + z k * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q +
      (localDispersion D.shell w q - linearDispersion D.shell w q) /
        criticalComplexCumulativeNormalization z (k - 1) ≠ 0 := by
  obtain ⟨hZ₀, hZ⟩ := criticalComplexPreviousNormalization_ratios z
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hz
  have hlχ : ‖(adaptedInfraredCutoff D k q : ℂ)‖ ≤ 1 := by
    have h := infraredCutoff_value_bounds D.shell (D.A ((infraredScale D.shell k)⁻¹ • q))
    change ‖(D.shell.chi (D.A ((infraredScale D.shell k)⁻¹ • q)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hzχ : ‖z k * (adaptedInfraredCutoff D k q : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hlχ).trans (hz k)
  have hN : 1 / 2 ≤ ‖1 + z k * (adaptedInfraredCutoff D k q : ℂ)‖ := by
    have h := norm_sub_le (1 + z k * (adaptedInfraredCutoff D k q : ℂ))
      (z k * (adaptedInfraredCutoff D k q : ℂ))
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hlin : infraredScale D.shell k / 2 ≤ ‖linearDispersion D.shell w q‖ := by
    rw [adaptedLinearDispersion_norm]
    exact hq.1
  have hA : (1 / 4 : ℝ) * (D.shell.dStar.val / (2 : ℝ) ^ k) ≤
      ‖(1 + z k * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q‖ := by
    rw [norm_mul]
    calc
      _ = (1 / 2 : ℝ) * (infraredScale D.shell k / 2) := by unfold infraredScale; ring
      _ ≤ _ := mul_le_mul hN hlin (by exact div_nonneg (div_pos D.shell.dStar.property (by positivity)).le (by norm_num)) (norm_nonneg _)
  exact (jetWickRunning_denominators_ne_zero le_rfl D.shell.dStar.property
    (by norm_num : (0 : ℝ) < 1 / 4) hB
    (hsmall.trans (by norm_num)) (fun i => criticalComplexCumulativeNormalization z (i - 1))
    hZ₀ hZ k _ _ hA hE).2

/-- The actual cumulative history on the ordinary shell is analytic
on the same open scalar domain as its coordinates. The chart condition
is the quadratic Taylor bound on each annulus for the prescribed cutoff. -/
theorem criticalComplexOrdinaryPairing_analyticOnNhd_of_remainderBound
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg × (ℤ × ℤ))
    {U : Set ℂ} (hU : IsOpen U) (z : ℂ → ℕ → ℂ)
    (hza : ∀ i ≤ k, AnalyticOnNhd ℂ (fun u => z u i) U)
    (hzb : ∀ u ∈ U, ∀ i, ‖z u i‖ ≤ 1 / 2)
    {B : ℝ} (hB : 0 ≤ B) (hsmall : B * D.shell.dStar.val ≤ 1 / 8)
    (hE : ∀ w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
        B * infraredScale D.shell k ^ 2) :
    AnalyticOnNhd ℂ (fun u =>
      (sourceRGShellPairing D (criticalComplexShells D (z u) false k)).value l m) U := by
  let Z (n : ℕ) (u : ℂ) := criticalComplexCumulativeNormalization (z u) n
  have hZa : ∀ n ≤ k, AnalyticOnNhd ℂ (Z n) U := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => analyticAt_const
    | succ n ih =>
      intro hn u hu
      exact (ih (n.le_succ.trans hn) u hu).mul (analyticAt_const.add (hza (n + 1) hn u hu))
  exact criticalComplexOrdinaryPairing_analyticOnNhd_of_hasNonzeroDenominator D k l m hU
    (Z (k - 1)) (fun u => z u k) (hZa _ (Nat.sub_le ..)) (hza _ le_rfl)
    (fun u hu => norm_pos_iff.mp
      (criticalComplexShell_ratio_le_gain D (z u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (hzb u hu) k).1)
    (fun u hu w q hq => criticalComplexOrdinaryDenominator_ne_zero_of_remainderBound
      D (z u) hB hsmall (hzb u hu) k w q hq (hE w q hq))

end TiltedIsing.Impl.RG
