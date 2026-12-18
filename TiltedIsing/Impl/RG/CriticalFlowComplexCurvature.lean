-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.RunningCurvatureComplexShell
import Mathlib.Tactic

/-! # Curvature of the complex causal shell

Lemma 5.20 [`lem:running-curvature`]. The denominator uses the previous
cumulative normalization, and the numerator uses the current field
ratio. The real size parameter used for estimates has no role in the
complex dependence of the multiplier.
-/

public section
namespace TiltedIsing.Impl.RG

/-- In the causal shell the sequence of cumulative factors starts with
two copies of one. All subsequent ratios are the prescribed complex
field ratios. -/
theorem criticalComplexPreviousNormalization_ratios
    (z : ℕ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1)
    (hz : ∀ k, ‖z k‖ ≤ ε) :
    let Z := fun k => criticalComplexCumulativeNormalization z (k - 1)
    Z 0 = 1 ∧ ∀ k, ‖Z (k + 1) / Z k - 1‖ ≤ ε := by
  intro Z
  have hpos (j : ℕ) : criticalComplexCumulativeNormalization z j ≠ 0 := by
    induction j with
    | zero => exact one_ne_zero
    | succ j ih =>
      rw [criticalComplexCumulativeNormalization]
      refine mul_ne_zero ih ?_
      intro h
      have he : z (j + 1) = -1 := eq_neg_of_add_eq_zero_right h
      have hn := hz (j + 1)
      rw [he, norm_neg, norm_one] at hn
      exact (not_le_of_gt hsmall) hn
  refine ⟨rfl, fun k => ?_⟩
  cases k with
  | zero =>
    change ‖(1 : ℂ) / 1 - 1‖ ≤ ε
    simpa only [div_one, sub_self, norm_zero] using hε
  | succ j =>
    change ‖criticalComplexCumulativeNormalization z (j + 1) /
      criticalComplexCumulativeNormalization z j - 1‖ ≤ ε
    rw [criticalComplexCumulativeNormalization, mul_div_cancel_left₀ _ (hpos j)]
    simpa only [add_sub_cancel_left] using hz (j + 1)

/-- The complex relative curvature in the causal denominator obeys
the same uniform scale gain as on the real history. -/
theorem criticalComplexShell_ratio_le_gain
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1) (hz : ∀ k, ‖z k‖ ≤ ε) (k : ℕ) :
    let Z := criticalComplexCumulativeNormalization z (k - 1)
    0 < ‖Z‖ ∧ ‖(infraredScale D.shell k : ℂ) / Z‖ ≤
      runningCurvatureGain D.shell 0 ε k := by
  obtain ⟨h₀, hr⟩ := criticalComplexPreviousNormalization_ratios z hε hsmall hz
  simpa only [Nat.zero_add] using runningCurvature_complexRatio_le_gain hsmall
    (Z := fun i => criticalComplexCumulativeNormalization z (i - 1)) h₀ hr D.shell 0 k

/-- A polydisc of radius `ε / 2` about any real absorption history
of radius `ε / 2` fits the same complex curvature bound. The radii
are in the causal ratio coordinates. -/
theorem criticalComplexShell_ratio_le_gain_of_near_real
    (D : AdaptedInfraredCutoffData) (z₀ : ℕ → ℝ) (z : ℕ → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1)
    (hz₀ : ∀ k, |z₀ k| ≤ ε / 2) (hz : ∀ k, ‖z k - (z₀ k : ℂ)‖ ≤ ε / 2) (k : ℕ) :
    let Z := criticalComplexCumulativeNormalization z (k - 1)
    0 < ‖Z‖ ∧ ‖(infraredScale D.shell k : ℂ) / Z‖ ≤ runningCurvatureGain D.shell 0 ε k := by
  apply criticalComplexShell_ratio_le_gain D z hε hsmall _ k
  intro i
  calc
    ‖z i‖ = ‖z i - (z₀ i : ℂ) + (z₀ i : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖z i - (z₀ i : ℂ)‖ + ‖(z₀ i : ℂ)‖ := norm_add_le _ _
    _ ≤ ε := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz i, hz₀ i]

/-- Exact identification of the complex full-minus-reference shell
with the rescaled adapted curvature difference. -/
theorem jetWickAdaptedRunningMultiplier_sub_reference_complex
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (q : ℝ × ℝ) :
    let s := infraredScale D.shell k
    let S := dressedSourceAdaptedCurvatureShell D k w (fun u => a (s • u)) 0
    jetWickAdaptedRunningMultiplier D k w a Z c false q -
      jetWickAdaptedRunningMultiplier D k w a Z c true q =
      c * ((S.withComplexRatio ((s : ℂ) / Z)).difference s q) := by
  intro s S
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcancel : s • (s⁻¹ • q) = q := by simp [smul_smul, hs.ne']
  have hlin : linearDispersion D.shell w (s⁻¹ • q) =
      (s : ℂ)⁻¹ * linearDispersion D.shell w q := by
    simp [linearDispersion, map_smul, RCLike.real_smul_eq_coe_mul]
  rw [RunningCurvatureShell.withComplexRatio_difference]
  have hc : S.cut (s⁻¹ • q) = (adaptedInfraredShellCutoff D k q : ℂ) := by
    have hres := adaptedInfraredShellCutoff_rescale D k (s⁻¹ • q)
    rw [hcancel] at hres
    exact congrArg Complex.ofReal hres.symm
  have hl : S.linear (s⁻¹ • q) =
      (s : ℂ)⁻¹ * (a q * linearDispersion D.shell w q) := by
    change a (s • (s⁻¹ • q)) * linearDispersion D.shell w (s⁻¹ • q) = _
    rw [hcancel, hlin, mul_left_comm]
  let E := localDispersion D.shell w q - linearDispersion D.shell w q
  have he : S.quadratic (s⁻¹ • q) = E / (s : ℂ) ^ 2 := by
    change (localDispersion D.shell w (s • (s⁻¹ • q)) -
      linearDispersion D.shell w (s • (s⁻¹ • q))) / (s : ℂ) ^ 2 = _
    rw [hcancel]
  rw [hc, hl, he]
  have hd : (s : ℂ)⁻¹ * (a q * linearDispersion D.shell w q) +
      (s : ℂ) / Z * (E / (s : ℂ) ^ 2) =
      (s : ℂ)⁻¹ * (a q * linearDispersion D.shell w q + E / Z) := by
    simp only [div_eq_mul_inv]
    field_simp [hsc]
    <;> ring
  change c * ((adaptedInfraredShellCutoff D k q : ℂ) /
      (a q * linearDispersion D.shell w q + E / Z)) -
    c * ((adaptedInfraredShellCutoff D k q : ℂ) / (a q * linearDispersion D.shell w q)) = _
  have hrescale (f d : ℂ) : (s : ℂ)⁻¹ * (f / ((s : ℂ)⁻¹ * d)) = f / d := by
    rw [div_mul_eq_div_div, div_inv_eq_mul, ← mul_div_assoc, mul_comm f (s : ℂ),
      ← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
  rw [hd, mul_sub (s : ℂ)⁻¹, hrescale, hrescale, mul_sub]

/-- A bounded complex ratio on the adapted shell preserves the
denominator and Gevrey bounds of its rescaled reference factors. -/
theorem criticalComplexShell_curvatureBounds_of_adaptedBounds
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) {ε δ A B K R : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1) (hz : ∀ k, ‖z k‖ ≤ ε)
    (k : ℕ) (w : Fin 2)
    (h₁ : runningCurvatureGain D.shell 0 ε k ≤ 1)
    (hB : 0 ≤ B) (hδ : runningCurvatureGain D.shell 0 ε k * B ≤ δ / 2) :
    let s := infraredScale D.shell k
    let Z := criticalComplexCumulativeNormalization z (k - 1)
    let a := fun q => 1 + z k * (adaptedInfraredCutoff D k (s • q) : ℂ)
    let S := dressedSourceAdaptedCurvatureShell D k w a 0
    DressedSourceAdaptedCurvatureShellBounds D δ A B K R S →
      DressedSourceAdaptedCurvatureShellBounds D δ A B K R
        (S.withComplexRatio ((s : ℂ) / Z)) := by
  intro s Z a S hS
  have hr := (criticalComplexShell_ratio_le_gain D z hε hsmall hz k).2
  exact hS.withComplexRatio _ (hr.trans h₁) ((mul_le_mul_of_nonneg_right hr hB).trans hδ)

/-- Pointwise holomorphic dependence on the previous cumulative
normalization and the current absorption on the nonvanishing domain. -/
theorem jetWickAdaptedRunningMultiplier_analyticAt_normalization
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
    (reference : Bool) (b : ℂ × ℂ) (hZ : b.1 ≠ 0)
    (hden : (1 + b.2 * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q +
      (if reference then 0 else (localDispersion D.shell w q - linearDispersion D.shell w q) / b.1)
      ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => jetWickAdaptedRunningMultiplier D k w
      (fun u => 1 + z.2 * (adaptedInfraredCutoff D k u : ℂ)) z.1 (1 + z.2) reference q) b := by
  have hfst : AnalyticAt ℂ (fun z : ℂ × ℂ => z.1) b := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2) b := analyticAt_snd
  have hA : AnalyticAt ℂ (fun z : ℂ × ℂ =>
      (1 + z.2 * (adaptedInfraredCutoff D k q : ℂ)) * linearDispersion D.shell w q) b :=
    (analyticAt_const.add (hsnd.mul analyticAt_const)).mul analyticAt_const
  have hC : AnalyticAt ℂ (fun z : ℂ × ℂ => 1 + z.2) b := analyticAt_const.add hsnd
  cases reference
  · simp only [Bool.false_eq_true, ite_false] at hden
    dsimp only [jetWickAdaptedRunningMultiplier, Bool.false_eq_true, ite_false]
    exact hC.mul (analyticAt_const.div (hA.add (analyticAt_const.div hfst hZ)) hden)
  · simp only [ite_true, add_zero] at hden
    dsimp only [jetWickAdaptedRunningMultiplier, ite_true]
    exact hC.mul (analyticAt_const.div hA hden)

/-- The complex causal scalar history stays in the small disc once
the unrescaled scalar estimate is established on admissible prefixes. -/
theorem criticalComplexScalarHistory_small_of_prefix_bound
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : let z := criticalComplexScalarHistory D l
      ∀ j, (∀ k ≤ j, ‖z k‖ ≤ b) →
        let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
          (JetKernel.zero D.shell.p) z true j
        ‖(-(U.localReadout (infraredScale D.shell (j + 1))).slope 0 0) /
          linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤ b) :
    ∀ j, ‖criticalComplexScalarHistory D l j‖ ≤ b := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa only [criticalComplexScalarHistory, norm_zero] using hb
    | succ k =>
      rw [criticalComplexScalarHistory_step]
      simpa only [neg_div, norm_neg] using h k (fun i hi => ih i (Nat.lt_succ_of_le hi))

/-- The actual complex scalar history closes its quadratic smallness
induction once the sampled shell estimates are available on the
admissible prefixes. In particular there is no condition on increments
of the prescribed quartic history. -/
theorem criticalComplexScalarHistory_small_of_theoremOne
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants) :
    ∃ K > 0, ∀ (l : ℕ → ℂ) (ε : ℝ),
      letI : JetSamplingKernel := jetF54SamplingKernel D
      let b := K * ε ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
      let z := criticalComplexScalarHistory D l
      let g k := sourceRGShellPairing D (criticalComplexShells D z true k)
      let H (j : ℕ) : JetKernelPrescribedHistory :=
        ⟨fun k => ⟨fun w => ((criticalComplexPureHistory l).q k).1 w / 2,
          ((criticalComplexPureHistory l).q k).2, l k⟩,
          fun k => if k < j then 1 + z (k + 1) else 1⟩
      0 ≤ ε → ε ≤ C.ε₀ → (∀ k, ‖l k‖ ≤ ε) →
      (C.c₁ / C.cΓ) * ((C.CLoc + C.C₁ * C.CLoc ^ 2) * ε) ≤ 1 →
      (∀ j, (∀ k ≤ j, ‖z k‖ ≤ b) →
        ∃ _ : JetKernelTreeShellControl (g j) C.κ (infraredScale D.shell j) C.c₁ C.cΓ,
        JetFlowTheorem1StatementWithSampling C g D.shell (H j)
          (JetKernel.zero D.shell.p) j ε 0) →
      ∀ j, ‖z j‖ ≤ b := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨K, hK, hscalar⟩ := criticalReferenceComplexScalarReadout_sampled_le_of_theoremOne C
  refine ⟨K, hK, ?_⟩
  intro l ε b z g H hε hεC hl hsmall hinput
  apply criticalComplexScalarHistory_small_of_prefix_bound D l (by dsimp [b]; positivity)
  intro _ j hj
  obtain ⟨S, hT⟩ := hinput j hj
  have hlocal : (H j).localCoefficients j = ⟨0, 0, l j⟩ := by
    simp [H, criticalComplexPureHistory, Pi.zero_def]
  exact hscalar D g (H j) j ε hε hεC ⟨l j, hlocal, hl j⟩ S hT hsmall

end TiltedIsing.Impl.RG

