-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PhysicalDispersion
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Quantitative moving-chart estimates

This is the chart estimate step in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]. The local inverse chart and the bare gradient are locally
Lipschitz because they are smooth. The theorem makes the source's sufficiently-small scale
condition explicit as `b⋆ s₀² < η`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-! ### Quantitative chart estimate helper -/

/-- The Euclidean norm on the six real physical chart parameters
`y=(y₀,y₁)∈ℂ×ℂ²` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalChartParameterNorm (y : PhysicalChartParameter) : ℝ :=
  Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2)

private theorem physicalChartParameterNorm_nonneg (y : PhysicalChartParameter) :
    0 ≤ physicalChartParameterNorm y := Real.sqrt_nonneg _

private theorem physicalChartParameterNorm_fst_le (y : PhysicalChartParameter) :
    ‖y.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hsum : ‖y.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.1‖ = Real.sqrt (‖y.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum

private theorem physicalChartParameterNorm_snd_fst_le (y : PhysicalChartParameter) :
    ‖y.2.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hsum : ‖y.2.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.2.1‖ = Real.sqrt (‖y.2.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum

private theorem physicalChartParameterNorm_snd_snd_le (y : PhysicalChartParameter) :
    ‖y.2.2‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hsum : ‖y.2.2‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖]
  calc
    ‖y.2.2‖ = Real.sqrt (‖y.2.2‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) :=
      Real.sqrt_le_sqrt hsum

private theorem bareGradientCoordinates_contDiff (D : BareDispersion) :
    ContDiff ℝ ∞ (bareGradientCoordinates D) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ D.μ) := by
    apply D.smooth.fderiv_right
    simp
  have h1 : ContDiff ℝ ∞ (fun p : ℂ => fderiv ℝ D.μ p (1 : ℂ)) :=
    hF.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p : ℂ => fderiv ℝ D.μ p Complex.I) :=
    hF.clm_apply contDiff_const
  exact h1.prodMk h2

/-- The quantitative chart estimates are uniform for all `|y|≤b⋆s₀` once `s₀,b⋆` are
sufficiently small. The constant `C` is independent of both parameters. -/
theorem dressedDispersionFamily_chartEstimate
    (D : BareDispersion) (p0 : ℂ) (hp0 : IsSimpleDispersionZero D p0) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ s0 : ℝ, ∀ hs0 : 0 < s0, ∀ bStar : ℝ,
        s0 ≤ 1 → 0 < bStar → bStar * s0 ^ 2 < η →
        ∀ y : PhysicalChartParameter,
          physicalChartParameterNorm y ≤ bStar * s0 →
          y ∈ physicalParameterChartDomain D p0 hp0 ⟨s0, hs0⟩ ∧
          ‖physicalChartPosition
              (physicalParameterLocalInverseData D p0 hp0).π ⟨s0, hs0⟩ y - p0‖ ≤
            C * s0 * physicalChartParameterNorm y ∧
          ‖physicalChartLinearCoefficient D
              (physicalParameterLocalInverseData D p0 hp0).π ⟨s0, hs0⟩ y -
              bareGradientCoordinates D p0‖ ≤ C * physicalChartParameterNorm y := by
  let I := physicalParameterLocalInverseData D p0 hp0
  have hpi₁ : ContDiffAt ℝ 1 I.π 0 := by
    exact I.smoothAtZero.of_le (by simp)
  have hgrad₁ : ContDiffAt ℝ 1 (bareGradientCoordinates D) p0 := by
    exact (bareGradientCoordinates_contDiff D).contDiffAt.of_le (by simp)
  obtain ⟨Kpi, Upi, hUpi, hLipi⟩ := hpi₁.exists_lipschitzOnWith
  obtain ⟨Kgrad, Ugrad, hUgrad, hLipgrad⟩ := hgrad₁.exists_lipschitzOnWith
  obtain ⟨rpi, hrpi, hballpi⟩ := Metric.mem_nhds_iff.mp hUpi
  obtain ⟨rgrad, hrgrad, hballgrad⟩ := Metric.mem_nhds_iff.mp hUgrad
  obtain ⟨rV, hrV, hballV⟩ :=
    Metric.mem_nhds_iff.mp (I.V_open.mem_nhds I.zero_mem)
  have hpi0 : (0 : ℂ) ∈ Upi := hballpi (Metric.mem_ball_self hrpi)
  have hgrad0 : p0 ∈ Ugrad := hballgrad (Metric.mem_ball_self hrgrad)
  let C : ℝ := 1 + (Kpi : ℝ) + (Kgrad : ℝ) * (Kpi : ℝ)
  let B : ℝ := (Kpi : ℝ) + (Kgrad : ℝ) * (Kpi : ℝ) + 1
  let η : ℝ := min (rpi / 2) (min (rgrad / (2 * B)) (rV / 2))
  have hC : 0 < C := by positivity
  have hη : 0 < η := by
    apply lt_min
    · positivity
    · apply lt_min
      · positivity
      · positivity
  refine ⟨C, η, hC, hη, ?_⟩
  intro s0 hs0 bStar hs0le hb hsmall y hy
  have hy0 : ‖y.1‖ ≤ bStar * s0 := by
    exact (physicalChartParameterNorm_fst_le y).trans hy
  have hy1 : ‖y.2.1‖ ≤ bStar * s0 := by
    exact (physicalChartParameterNorm_snd_fst_le y).trans hy
  have hy2 : ‖y.2.2‖ ≤ bStar * s0 := by
    exact (physicalChartParameterNorm_snd_snd_le y).trans hy
  have hmul : ‖(s0 : ℂ) * y.1‖ = s0 * ‖y.1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hparam : ‖(s0 : ℂ) * y.1‖ < η := by
    rw [hmul]
    have hbound : s0 * (bStar * s0) < η := by
      nlinarith [hs0, hb, hsmall]
    have hy0' := mul_le_mul_of_nonneg_left hy0 hs0.le
    nlinarith [hy0']
  have hηpi : η ≤ rpi / 2 := min_le_left _ _
  have hηgrad : η ≤ rgrad / (2 * B) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hηV : η ≤ rV / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hinput : ‖(s0 : ℂ) * y.1‖ < rpi := by
    exact lt_of_lt_of_le hparam (by linarith [hrpi, hηpi])
  have hinputV : ‖(s0 : ℂ) * y.1‖ < rV := by
    exact lt_of_lt_of_le hparam (by linarith [hrV, hηV])
  have hinputMem : (s0 : ℂ) * y.1 ∈ Upi :=
    hballpi (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hinput))
  have hpLip := hLipi.dist_le_mul ((s0 : ℂ) * y.1) hinputMem 0 hpi0
  have hpBound : ‖I.π ((s0 : ℂ) * y.1) - I.π 0‖ ≤
      (Kpi : ℝ) * ‖(s0 : ℂ) * y.1 - 0‖ := by
    simpa [dist_eq_norm] using hpLip
  have hpInputNorm : ‖(s0 : ℂ) * y.1 - 0‖ = s0 * ‖y.1‖ := by
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hpFormula : physicalChartPosition I.π ⟨s0, hs0⟩ y = I.π ((s0 : ℂ) * y.1) := rfl
  have hp0Formula : I.π 0 = p0 := I.π_zero
  have hpBound' : ‖physicalChartPosition I.π ⟨s0, hs0⟩ y - p0‖ ≤
      (Kpi : ℝ) * s0 * physicalChartParameterNorm y := by
    have hsub : I.π ((s0 : ℂ) * y.1) - p0 =
        I.π ((s0 : ℂ) * y.1) - I.π 0 :=
      congrArg (fun z : ℂ => I.π ((s0 : ℂ) * y.1) - z) hp0Formula.symm
    calc
      ‖physicalChartPosition I.π ⟨s0, hs0⟩ y - p0‖ =
          ‖I.π ((s0 : ℂ) * y.1) - I.π 0‖ := by
        rw [hpFormula]
        exact congrArg norm hsub
      _ ≤
          (Kpi : ℝ) * ‖(s0 : ℂ) * y.1 - 0‖ := hpBound
      _ = (Kpi : ℝ) * (s0 * ‖y.1‖) := by rw [hpInputNorm]
      _ ≤ (Kpi : ℝ) * (s0 * physicalChartParameterNorm y) := by
        gcongr
        exact physicalChartParameterNorm_fst_le y
      _ = (Kpi : ℝ) * s0 * physicalChartParameterNorm y := by ring
  have hpSmall : ‖physicalChartPosition I.π ⟨s0, hs0⟩ y - p0‖ < rgrad := by
    have hnormy : physicalChartParameterNorm y ≤ bStar * s0 := hy
    have hpstep : (Kpi : ℝ) * s0 * physicalChartParameterNorm y ≤
        (Kpi : ℝ) * (bStar * s0 ^ 2) := by
      calc
        (Kpi : ℝ) * s0 * physicalChartParameterNorm y =
            ((Kpi : ℝ) * s0) * physicalChartParameterNorm y := by ring
        _ ≤ ((Kpi : ℝ) * s0) * (bStar * s0) :=
          mul_le_mul_of_nonneg_left hnormy (by positivity)
        _ = (Kpi : ℝ) * (bStar * s0 ^ 2) := by ring
    have hscale : (Kpi : ℝ) * (bStar * s0 ^ 2) < rgrad := by
      have hBpos : 0 < B := by dsimp [B]; positivity
      have hBη : B * η ≤ rgrad / 2 := by
        have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B)).1 hηgrad
        nlinarith [hmul]
      have hKpiNonneg : 0 ≤ (Kpi : ℝ) := NNReal.coe_nonneg _
      have hKgradNonneg : 0 ≤ (Kgrad : ℝ) := NNReal.coe_nonneg _
      have hKleB : (Kpi : ℝ) ≤ B := by
        dsimp [B]
        nlinarith [mul_nonneg hKgradNonneg hKpiNonneg]
      calc
        (Kpi : ℝ) * (bStar * s0 ^ 2) ≤ B * (bStar * s0 ^ 2) :=
          mul_le_mul_of_nonneg_right hKleB (by positivity)
        _ < B * η := by nlinarith [hBpos, hsmall]
        _ ≤ rgrad / 2 := hBη
        _ < rgrad := by linarith [hrgrad]
    exact lt_of_le_of_lt (hpBound'.trans hpstep) hscale
  have hpInGrad : physicalChartPosition I.π ⟨s0, hs0⟩ y ∈ Ugrad :=
    hballgrad (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hpSmall))
  have hgradLip := hLipgrad.dist_le_mul
    (physicalChartPosition I.π ⟨s0, hs0⟩ y) hpInGrad p0 hgrad0
  have hgradBound : ‖bareGradientCoordinates D
        (physicalChartPosition I.π ⟨s0, hs0⟩ y) -
        bareGradientCoordinates D p0‖ ≤
      (Kgrad : ℝ) *
        ‖physicalChartPosition I.π ⟨s0, hs0⟩ y - p0‖ := by
    simpa [dist_eq_norm] using hgradLip
  have hySecond : ‖y.2‖ ≤ physicalChartParameterNorm y := by
    rw [Prod.norm_def]
    exact max_le_iff.mpr ⟨physicalChartParameterNorm_snd_fst_le y,
      physicalChartParameterNorm_snd_snd_le y⟩
  rw [hpFormula] at hgradBound
  have hgradBound' :
      ‖bareGradientCoordinates D (I.π ((s0 : ℂ) * y.1)) -
        bareGradientCoordinates D p0‖ ≤
      (Kgrad : ℝ) * ((Kpi : ℝ) * s0 * physicalChartParameterNorm y) := by
    calc
      _ ≤ (Kgrad : ℝ) *
          ‖physicalChartPosition I.π ⟨s0, hs0⟩ y - p0‖ := hgradBound
      _ ≤ (Kgrad : ℝ) * ((Kpi : ℝ) * s0 * physicalChartParameterNorm y) :=
        mul_le_mul_of_nonneg_left hpBound' (by positivity)
  have hellBound :
      ‖physicalChartLinearCoefficient D I.π ⟨s0, hs0⟩ y -
        bareGradientCoordinates D p0‖ ≤
      ((Kgrad : ℝ) * (Kpi : ℝ) * s0 + 1) * physicalChartParameterNorm y := by
    rw [physicalChartLinearCoefficient, hpFormula]
    calc
      ‖bareGradientCoordinates D (I.π ((s0 : ℂ) * y.1)) - y.2 -
          bareGradientCoordinates D p0‖ =
        ‖(bareGradientCoordinates D (I.π ((s0 : ℂ) * y.1)) -
            bareGradientCoordinates D p0) + (-y.2)‖ := by
        congr 1
        abel
      _ ≤
        ‖bareGradientCoordinates D (I.π ((s0 : ℂ) * y.1)) -
            bareGradientCoordinates D p0‖ + ‖y.2‖ := by
          simpa only [norm_neg] using
            (norm_add_le
              (bareGradientCoordinates D (I.π ((s0 : ℂ) * y.1)) -
                bareGradientCoordinates D p0) (-y.2))
      _ ≤ (Kgrad : ℝ) * ((Kpi : ℝ) * s0 *
            physicalChartParameterNorm y) + physicalChartParameterNorm y :=
          add_le_add hgradBound' hySecond
      _ = ((Kgrad : ℝ) * (Kpi : ℝ) * s0 + 1) *
            physicalChartParameterNorm y := by ring
  have hCpi_le : (Kpi : ℝ) ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (NNReal.coe_nonneg Kgrad) (NNReal.coe_nonneg Kpi)]
  have hCgrad : (Kgrad : ℝ) * (Kpi : ℝ) * s0 + 1 ≤ C := by
    dsimp [C]
    nlinarith [hs0le, mul_nonneg (show 0 ≤ (Kgrad : ℝ) * (Kpi : ℝ) by positivity)
      (show 0 ≤ 1 - s0 by linarith)]
  have hyDomain : y ∈ physicalParameterChartDomain D p0 hp0 ⟨s0, hs0⟩ := by
    change (s0 : ℂ) * y.1 ∈ I.V
    exact hballV (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hinputV))
  refine ⟨?_, ?_, ?_⟩
  · exact hyDomain
  · calc
      ‖physicalChartPosition I.π ⟨s0, hs0⟩ y - p0‖ ≤
          (Kpi : ℝ) * s0 * physicalChartParameterNorm y := hpBound'
      _ ≤ C * s0 * physicalChartParameterNorm y := by
          calc
            (Kpi : ℝ) * s0 * physicalChartParameterNorm y =
                ((Kpi : ℝ) * s0) * physicalChartParameterNorm y := by ring
            _ ≤ (C * s0) * physicalChartParameterNorm y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCpi_le hs0.le)
                (physicalChartParameterNorm_nonneg y)
            _ = C * s0 * physicalChartParameterNorm y := by ring
  · calc
      ‖physicalChartLinearCoefficient D I.π ⟨s0, hs0⟩ y -
          bareGradientCoordinates D p0‖ ≤
          ((Kgrad : ℝ) * (Kpi : ℝ) * s0 + 1) * physicalChartParameterNorm y := hellBound
      _ ≤ C * physicalChartParameterNorm y :=
        mul_le_mul_of_nonneg_right hCgrad (physicalChartParameterNorm_nonneg y)

end TiltedIsing.Impl.RG

/-!
## Quantitative chart estimate helper

This helper proves the two local estimates in the paragraph in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]. It does not state the full graph node: that node also requires uniform bounds on
`A_y` and `A_y^{-1}`, fixed disjoint support charts, and a common inner cutoff region for the bare
zeros. Those clauses use the inherited two-zero separation data described in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`], which is not
present in the `BareDispersion` carrier.

The helper statement is:

```lean
theorem dressedDispersionFamily_chartEstimate
    (D : BareDispersion) (p0 : ℂ) (hp0 : IsSimpleDispersionZero D p0) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ s0 : ℝ, ∀ hs0 : 0 < s0, ∀ bStar : ℝ,
        s0 ≤ 1 → 0 < bStar → bStar * s0 ^ 2 < η →
        ∀ y : PhysicalChartParameter,
          physicalChartParameterNorm y ≤ bStar * s0 →
          y ∈ physicalParameterChartDomain D p0 hp0 ⟨s0, hs0⟩ ∧
          ‖physicalChartPosition
              (physicalParameterLocalInverseData D p0 hp0).π ⟨s0, hs0⟩ y - p0‖ ≤
            C * s0 * physicalChartParameterNorm y ∧
          ‖physicalChartLinearCoefficient D
              (physicalParameterLocalInverseData D p0 hp0).π ⟨s0, hs0⟩ y -
              bareGradientCoordinates D p0‖ ≤ C * physicalChartParameterNorm y
```

* Smooth local inverse `π`: `physicalParameterLocalInverseData D p0 hp0` and its `smoothAtZero`.
* Lipschitz bare gradient: derived from `D.smooth` by differentiating once more and applying
  local Lipschitz continuity to `bareGradientCoordinates D`.
* Small chart parameters `|y|≤b⋆s₀`: `physicalChartParameterNorm y ≤ bStar * s0`.
* `|p(y)-p⁰|≤C s₀|y|`: the first quantitative inequality.
* `|ℓ(y)-ℓ⁰|≤C|y|`: the second quantitative inequality.
-/

