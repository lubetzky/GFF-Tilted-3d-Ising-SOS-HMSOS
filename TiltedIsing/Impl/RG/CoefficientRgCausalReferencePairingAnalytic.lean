-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic

/-! # Analytic reference covariance on the prescribed scalar disc -/

public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem norm_one_add_mul_lower {z a : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (ha : ‖a‖ ≤ 1) : 1 - r ≤ ‖1 + z * a‖ := by
  have h := norm_sub_le (1 + z * a) (z * a)
  rw [add_sub_cancel_right, norm_one] at h
  have hza : ‖z * a‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans hz
  linarith

private theorem hasDerivAt_integral_reference_ratio
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f a : α → ℂ}
    (hf : Integrable f μ) (ha : Measurable a) (ha₁ : ∀ q, ‖a q‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun u : ℂ => ∫ q, (1 + u) * f q / (1 + u * a q) ∂μ)
      (∫ q, f q * (1 - a q) / (1 + z * a q) ^ 2 ∂μ) z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  let F (u : ℂ) (q : α) := (1 + u) * f q / (1 + u * a q)
  let F' (u : ℂ) (q : α) := f q * (1 - a q) / (1 + u * a q) ^ 2
  have hl (u : ℂ) (hu : u ∈ ball 0 r) (q : α) : 1 - r ≤ ‖1 + u * a q‖ :=
    norm_one_add_mul_lower (mem_ball_zero_iff.mp hu).le (ha₁ q)
  have hd (u : ℂ) (hu : u ∈ ball 0 r) (q : α) : (1 + u * a q : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hr).trans_le (hl u hu q))
  have hz' : z ∈ ball 0 r := mem_ball_zero_iff.mpr hzr
  have hmeas (u : ℂ) : Measurable (fun q => 1 + u * a q) :=
    measurable_const.add (measurable_const.mul ha)
  have hnum : Integrable (fun q => (1 + z) * f q) μ := hf.const_mul _
  have hFmeas (u : ℂ) : AEStronglyMeasurable (F u) μ :=
    (aestronglyMeasurable_const.mul hf.aestronglyMeasurable).mul
      (hmeas u).inv.aestronglyMeasurable
  have hFint : Integrable (F z) μ := by
    refine (hnum.norm.div_const (1 - r)).mono' (hFmeas z) (Eventually.of_forall fun q => ?_)
    rw [show F z q = (1 + z) * f q / (1 + z * a q) from rfl, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hr) (hl z hz' q)
  have hF'meas : AEStronglyMeasurable (F' z) μ :=
    (hf.aestronglyMeasurable.mul (measurable_const.sub ha).aestronglyMeasurable).mul
      ((hmeas z).pow_const 2).inv.aestronglyMeasurable
  have hbound (q : α) (u : ℂ) (hu : u ∈ ball 0 r) :
      ‖F' u q‖ ≤ ‖f q‖ * 2 / (1 - r) ^ 2 := by
    have hsub : ‖1 - a q‖ ≤ 2 := (norm_sub_le _ _).trans
      (by rw [norm_one]; linarith [ha₁ q])
    dsimp [F']
    rw [norm_div, norm_mul, norm_pow]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (sub_nonneg.mpr hr.le) (hl u hu q) 2)
  have hdiff (q : α) (u : ℂ) (hu : u ∈ ball 0 r) : HasDerivAt (F · q) (F' u q) u := by
    have hden : HasDerivAt (fun v : ℂ => 1 + v * a q) (a q) u := by
      simpa using ((hasDerivAt_id u).mul_const (a q)).const_add (1 : ℂ)
    have hnum : HasDerivAt (fun v : ℂ => (1 + v) * f q) (f q) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℂ)).mul_const (f q)
    have heq : f q * (1 + u * a q) - (1 + u) * f q * a q = f q * (1 - a q) := by
      ring
    simpa only [F, F', Pi.div_def, heq] using hnum.div hden (hd u hu q)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds hz') (Eventually.of_forall hFmeas) hFint hF'meas
    (Eventually.of_forall hbound) ((hf.norm.mul_const 2).div_const ((1 - r) ^ 2))
    (Eventually.of_forall hdiff)).2

private theorem criticalComplexShell_reference_factor
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells D z true k w q =
      (1 + z k) * (adaptedLinearInfraredShellMultiplier D k w q /
        (1 + z k * (adaptedInfraredCutoff D k q : ℂ))) := by
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true]
  rw [adaptedLinearInfraredShellMultiplier]
  split_ifs with h
  · rw [div_div, mul_comm (linearDispersion D.shell w q)]
  · rw [not_ne_iff.mp h, mul_zero, div_zero, mul_zero, zero_div, mul_zero]

/-- The Fourier multiplier obtained by differentiating the scalar
normalization in a pure reference shell. -/
@[expose] noncomputable def criticalComplexReferenceScalarMark
    (D : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let χ := (adaptedInfraredCutoff D k q : ℂ)
  adaptedLinearInfraredShellMultiplier D k w q * (1 - χ) / (1 + z * χ) ^ 2

/-- Differentiation of the signed reference pairing inserts the scalar
mark on its actual Fourier multiplier, including the derivative of
the numerator normalization (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem criticalComplexReferencePairing_hasDerivAt
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg × (ℤ × ℤ))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun u : ℂ =>
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k)).value l m)
      ((sourceRGShellPairing D (criticalComplexReferenceScalarMark D k z)).value l m) z := by
  classical
  change HasDerivAt (fun u : ℂ => jetKernelOneStepShellPairing
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1
      (criticalComplexShells D (fun _ => u) true k w))) l m)
    (jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1
        (criticalComplexReferenceScalarMark D k z w))) l m) z
  by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1
  · let w := infraredLabelFlavor l.1.1
    let x := l.2 - m.2
    let a (q : ℂ) : ℂ := (adaptedInfraredCutoff D k (q.re, q.im) : ℂ)
    let f (q : ℂ) : ℂ :=
      jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
        (jetLegMultiplier (jetBlackLabel w) l.1.2 (q.re, q.im) *
          jetLegMultiplier (jetWhiteLabel w) m.1.2 (q.re, q.im) *
          jetShellInverseDensity 1 (adaptedLinearInfraredShellMultiplier D k w) q)
    have hcoords : Continuous (fun q : ℂ => (q.re, q.im)) := by fun_prop
    have hlin : Continuous (adaptedLinearInfraredShellMultiplier D k w) :=
      (adaptedLinearInfraredShellMultiplier_contDiff D k w).continuous
    have hcut : Continuous (adaptedInfraredCutoff D k) := by
      unfold adaptedInfraredCutoff
      exact D.shell.chi_gevreyTwo.1.continuous.comp
        (D.A.continuous.comp (continuous_const_smul _))
    have ha : Measurable a :=
      (Complex.continuous_ofReal.comp (hcut.comp hcoords)).measurable
    have ha₁ (q : ℂ) : ‖a q‖ ≤ 1 := by
      obtain ⟨h₀, h₁⟩ := infraredCutoff_value_bounds D.shell
        (D.A ((infraredScale D.shell k)⁻¹ • (q.re, q.im)))
      rw [show a q = (D.shell.chi
        (D.A ((infraredScale D.shell k)⁻¹ • (q.re, q.im))) : ℂ) from rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
      exact h₁
    have hcont : Continuous f := by
      simp only [f, jetShellPhase, jetLegMultiplier, Fin.prod_univ_two,
        jetShellInverseDensity, jetMomentumCoordinate]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
      fun_prop
    have hcomp : HasCompactSupport f := by
      apply HasCompactSupport.intro' (isCompact_closedBall (0 : ℂ)
        (jetWickAdaptedRadius D k)) isClosed_closedBall
      intro q hq
      have hzero : adaptedLinearInfraredShellMultiplier D k w (q.re, q.im) = 0 := by
        by_contra hne
        have hwindow := adaptedLinearInfraredShellMultiplier_ne_zero_implies_window D k w _ hne
        exact hq (mem_closedBall_zero_iff.mpr
          (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q hwindow))
      simp [f, jetShellInverseDensity, hzero]
    have hF := hasDerivAt_integral_reference_ratio
      (hcont.integrable_of_hasCompactSupport hcomp (μ := volume)) ha ha₁ hz
    have heq : (fun z : ℂ => jetKernelOneStepShellPairing
        (jetShellMultiplierJets (fun w => jetShellInverseDensity 1
          (criticalComplexShells D (fun _ => z) true k w))) l m) =
        fun u => ∫ q, (1 + u) * f q / (1 + u * a q) := by
      funext u
      simp only [jetKernelOneStepShellPairing, ite_eq_left h, jetShellMultiplierJets]
      congr 1
      funext q
      simp only [criticalComplexShell_reference_factor, jetShellInverseDensity, f, a, w, x]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq, jetKernelOneStepShellPairing, ite_eq_left h, jetShellMultiplierJets]
    convert hF using 2
    funext q
    simp only [criticalComplexReferenceScalarMark, jetShellInverseDensity, f, a, w, x]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  · simpa only [jetKernelOneStepShellPairing, ite_eq_right h] using
      hasDerivAt_const z (0 : ℂ)

/-- The actual signed reference jet pairing, with both leg derivatives,
is analytic in the shell's scalar coordinate on the open unit disc.
The disc is independent of the chart, shell, leg indices and sites.
This gives the reference line analyticity used before the finite
history compositions in Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem criticalComplexReferencePairing_analyticOnNhd
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg × (ℤ × ℤ)) :
    AnalyticOnNhd ℂ (fun z : ℂ =>
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true k)).value l m)
      (ball 0 1) :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (criticalComplexReferencePairing_hasDerivAt D k l m
      (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt) isOpen_ball

/-- In a finite history, a reference shell uses only its own scalar
coordinate. The signed spatial pairing is analytic after any analytic
substitution into that coordinate with modulus strictly below one. -/
theorem criticalComplexReferencePairing_analyticAt_of_history
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg × (ℤ × ℤ))
    (z : E → ℕ → ℂ) (x : E) (hz : AnalyticAt ℂ (fun u => z u k) x)
    (hsmall : ‖z x k‖ < 1) :
    AnalyticAt ℂ (fun u =>
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k)).value l m) x := by
  have h := criticalComplexReferencePairing_analyticOnNhd D k l m
    (z x k) (mem_ball_zero_iff.mpr hsmall)
  have heq (u : E) :
      criticalComplexShells D (fun _ => z u k) true k =
        criticalComplexShells D (z u) true k := by
    funext w q
    simp only [criticalComplexShell_reference_factor]
  simpa only [Function.comp_def, heq] using h.comp (f := fun u : E => z u k) (x := x) hz

private theorem sum_norm_deriv_le_of_sum_norm_le
    {ι : Type*} {U : Set ℂ} {f : ι → ℂ → ℂ} {z : ℂ} {r C : ℝ}
    (hr : 0 < r) (hU : closedBall z r ⊆ U)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (s : Finset ι) (hbound : ∀ u ∈ sphere z r, ∑ i ∈ s, ‖f i u‖ ≤ C) :
    ∑ i ∈ s, ‖deriv (f i) z‖ ≤ C / r := by
  classical
  let L := (PiLp.continuousLinearEquiv 1 ℂ (fun _ : s => ℂ)).symm
  let F (u : ℂ) := L (fun i => f i u)
  have hnorm (v : s → ℂ) : ‖L v‖ = ∑ i : s, ‖v i‖ := by
    rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simp [L]
  have hFdiff : DifferentiableOn ℂ F (closedBall z r) := by
    intro u hu
    have h : AnalyticAt ℂ (fun v (i : s) => f i v) u :=
      analyticAt_pi_iff.mpr fun i => hf i u (hU hu)
    exact ((L.toContinuousLinearMap.analyticAt _).comp h).differentiableAt.differentiableWithinAt
  have hz : z ∈ U := hU (mem_closedBall_self hr.le)
  have hD : HasDerivAt F (L fun i => deriv (f i) z) z :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
      (hasDerivAt_pi.mpr fun i : s => (hf i z hz).differentiableAt.hasDerivAt)
  have hC : ∀ u ∈ sphere z r, ‖F u‖ ≤ C := by
    intro u hu
    rw [show F u = L (fun i => f i u) from rfl, hnorm,
      Finset.sum_coe_sort s (fun i => ‖f i u‖)]
    exact hbound u hu
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hFdiff.mono closure_ball_subset_closedBall).diffContOnCl hC
  rwa [hD.deriv, hnorm, Finset.sum_coe_sort s (fun i => ‖deriv (f i) z‖)] at h

/-- The scalar derivative of the actual reference shell has the same
weighted spatial line bound as the complex circle data, with the Cauchy
factor `1 / r`. The finite `ℓ¹` Cauchy estimate keeps a single line
constant for all displacements and both leg orders. This is the marked
propagator bound used in the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem criticalComplexReferencePairing_deriv_lineBound_of_circle
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg)
    {κ c₁ cΓ r : ℝ} {z : ℂ} (hr : 0 < r) (hz : ‖z‖ + r < 1)
    (hS : ∀ u ∈ sphere z r, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
      κ (infraredScale D.shell k) c₁ cΓ)) :
    let g (x : ℤ × ℤ) (u : ℂ) :=
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k)).value (l, x) (m, 0)
    let s := infraredScale D.shell k
    let a (x : ℤ × ℤ) := ‖deriv (g x) z‖ * jetKernelOneStepLineWeight κ s x
    Summable a ∧ (∑' x, a x) ≤ (c₁ * s ^ (l.2.order + m.2.order) / s) / r := by
  intro g s a
  let W := jetKernelOneStepLineWeight κ s
  let f (x : ℤ × ℤ) (u : ℂ) := (W x : ℂ) * g x u
  have hW (x : ℤ × ℤ) : 0 ≤ W x := by
    unfold W jetKernelOneStepLineWeight
    positivity
  have hU : closedBall z r ⊆ ball (0 : ℂ) 1 := by
    intro u hu
    have hu' : ‖u - z‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hu
    apply mem_ball_zero_iff.mpr
    calc
      ‖u‖ = ‖u - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 := by linarith
  have heq (x : ℤ × ℤ) (u : ℂ) : ‖f x u‖ = ‖g x u‖ * W x := by
    rw [show f x u = (W x : ℂ) * g x u from rfl,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW x), mul_comm]
  have hderiv (x : ℤ × ℤ) : ‖deriv (f x) z‖ = a x := by
    change ‖deriv (fun u => (W x : ℂ) * g x u) z‖ = _
    rw [deriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hW x)]
    exact mul_comm _ _
  have hfin (t : Finset (ℤ × ℤ)) : ∑ x ∈ t, a x ≤
      (c₁ * s ^ (l.2.order + m.2.order) / s) / r := by
    simp_rw [← hderiv]
    refine sum_norm_deriv_le_of_sum_norm_le hr hU (fun x => ?_) t (fun u hu => ?_)
    · exact analyticOnNhd_const.mul (criticalComplexReferencePairing_analyticOnNhd D k (l, x) (m, 0))
    · obtain ⟨S⟩ := hS u hu
      simp_rw [heq]
      exact ((S.line_summable l m).sum_le_tsum t
        (fun x _ => mul_nonneg (norm_nonneg _) (hW x))).trans (S.line_bound l m)
  have hs := summable_of_sum_le (fun x => mul_nonneg (norm_nonneg _) (hW x)) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Use half the scalar radius as the Cauchy radius throughout the inner
ball. The line constant for a marked shell precedes the shell index and
history when the unmarked complex shell bounds hold with common data. -/
theorem criticalComplexReferenceScalarMark_lineBound_of_shellBounds
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg)
    {κ c₁ cΓ b : ℝ} (hb : 0 < b) (hb₁ : b < 1)
    (hS : ∀ u : ℂ, ‖u‖ ≤ b → SourceRGShellBounds D k κ c₁ cΓ
      (criticalComplexShells D (fun _ => u) true k))
    (z : ℂ) (hz : ‖z‖ ≤ b / 2) :
    let g := sourceRGShellPairing D (criticalComplexReferenceScalarMark D k z)
    let s := infraredScale D.shell k
    let a (x : ℤ × ℤ) := ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
    Summable a ∧ (∑' x, a x) ≤ (2 * c₁ / b) * s ^ (l.2.order + m.2.order) / s := by
  have hsmall : ‖z‖ + b / 2 < 1 := by linarith
  have hcircle (u : ℂ) (hu : u ∈ sphere z (b / 2)) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
        κ (infraredScale D.shell k) c₁ cΓ) := by
    have hu' : ‖u - z‖ = b / 2 := by simpa only [mem_sphere, dist_eq_norm] using hu
    refine (hS u ?_).1.2
    have h := norm_add_le (u - z) z
    rw [sub_add_cancel, hu'] at h
    linarith
  have h := criticalComplexReferencePairing_deriv_lineBound_of_circle D k l m
    (half_pos hb) hsmall hcircle
  dsimp only at h
  have hz₁ : ‖z‖ < 1 := by linarith
  simp_rw [(criticalComplexReferencePairing_hasDerivAt D k _ _ hz₁).deriv] at h
  obtain ⟨hs, hsum⟩ := h
  refine ⟨hs, hsum.trans_eq ?_⟩
  ring

end TiltedIsing.Impl.RG
