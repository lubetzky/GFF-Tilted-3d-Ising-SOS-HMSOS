-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartMassNotKept
import Mathlib.Tactic

/-! # The rate and the factor `δ` of the chart mass

Two conversions of `uvPlaneRows_chartMass_le_of_notKept` to the form of the consumer
`PhysicalT3UVSectionS8Mass`. First, the decay of the inputs that are not kept,
`exp (-c √(s min (R, N-1)))` with `R = (sys/4 - 1 - ρ₀)/6` and `N = cstar * scale`, is at most a constant
times `exp (-rate √(scale * s))` (`uvPlane_decay_le_rate`): by the lower bound of the systole by
`scale/(24 H)` and `√(u + v) ≤ √u + √v`. Second, the constant of the series is a constant times `δ`
when the cap and the magnitude of the compensator are (`uvPlane_seriesConst_le`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- A square root of a quantity bounded by a sum. -/
theorem uvPlane_sqrt_le_add {p q r : ℝ} (hr : 0 ≤ r) (h : p ≤ q + r) :
    Real.sqrt p ≤ Real.sqrt q + Real.sqrt r := by
  by_cases hq : 0 ≤ q
  · refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hq, Real.sq_sqrt hr, Real.sqrt_nonneg q, Real.sqrt_nonneg r,
      mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg r)]
  · have hq0 : Real.sqrt q = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.mp hq).le
    rw [hq0, zero_add]
    exact Real.sqrt_le_sqrt (by linarith [not_le.mp hq])

/-- The decay of the inputs that are not kept, in the rate of the consumer. -/
theorem uvPlane_decay_le_rate {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H) {s c ρ₀ : ℝ}
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hρ₀ : 0 ≤ ρ₀) :
    Real.exp (-c * Real.sqrt (s * min ((vacuumTreeSystole T / 4 - 1 - ρ₀) / 6)
        (D.cstar * (T.scale : ℝ) - 1))) ≤
      Real.exp (c * Real.sqrt (s * (1 + ρ₀))) *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) * Real.sqrt ((T.scale : ℝ) * s)) := by
  have hHpos : 0 < H := lt_of_lt_of_le D.shapeConstant_pos hH
  have hq := vacuumTreeSystole_quarter_ge D hT hH
  have hx : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
  set a : ℝ := min (1 / (144 * H)) D.cstar with ha
  have ha0 : 0 ≤ a := le_min (by positivity) D.cstar_pos.le
  have ha1 : a ≤ 1 / (144 * H) := min_le_left _ _
  have ha2 : a ≤ D.cstar := min_le_right _ _
  set m : ℝ := min ((vacuumTreeSystole T / 4 - 1 - ρ₀) / 6) (D.cstar * (T.scale : ℝ) - 1) with hm
  have e1 : a * (T.scale : ℝ) ≤ (T.scale : ℝ) / (24 * H) / 6 := by
    calc a * (T.scale : ℝ) ≤ 1 / (144 * H) * (T.scale : ℝ) :=
          mul_le_mul_of_nonneg_right ha1 hx
      _ = (T.scale : ℝ) / (24 * H) / 6 := by field_simp; ring
  have e2 : a * (T.scale : ℝ) ≤ D.cstar * (T.scale : ℝ) := mul_le_mul_of_nonneg_right ha2 hx
  have hm1 : a * (T.scale : ℝ) ≤ m + (1 + ρ₀) := by
    have h1 : a * (T.scale : ℝ) - (1 + ρ₀) ≤ (vacuumTreeSystole T / 4 - 1 - ρ₀) / 6 := by
      linarith
    have h2 : a * (T.scale : ℝ) - (1 + ρ₀) ≤ D.cstar * (T.scale : ℝ) - 1 := by linarith
    have := le_min h1 h2
    linarith
  have hsq : Real.sqrt a * Real.sqrt ((T.scale : ℝ) * s) ≤
      Real.sqrt (s * m) + Real.sqrt (s * (1 + ρ₀)) := by
    rw [← Real.sqrt_mul ha0]
    refine uvPlane_sqrt_le_add (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left hm1 hs]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc' := mul_le_mul_of_nonneg_left hsq hc
  nlinarith [hc']

/-- The constant of the series, linear in `δ` once the cap and the magnitude are. -/
@[expose] noncomputable def uvPlaneSeriesConst (s t ρ a₁ Y : ℝ) : ℝ :=
  (s⁻¹) ^ 2 * ((a₁ + 4 * (a₁ + 7 * t ^ 2 * s * Y)) *
      ((8 * (ρ * Real.sqrt s / t)) ^ 2 / (1 - 8 * (ρ * Real.sqrt s / t)))) +
    uvPlaneChartCoef ρ s 0 * (14 * s * Y)

/-- **The series constant is a constant times `δ`.** -/
theorem uvPlane_seriesConst_le {s t ρ δ a₁ Y mag : ℝ} {cap Den : ℝ≥0∞} (hs : 0 < s) (ht : 0 < t)
    (hρ : 0 ≤ ρ) (hr : 8 * (ρ * Real.sqrt s / t) < 1) (hδ : 0 ≤ δ) (ha₁ : 0 ≤ a₁) (hY : 0 ≤ Y)
    (hmag0 : 0 ≤ mag) (hmag : mag ≤ Y * δ) (hcap : cap ≤ ENNReal.ofReal (a₁ * δ))
    (hDen : (4 : ℝ≥0∞)⁻¹ ≤ Den) :
    ENNReal.ofReal ((s⁻¹) ^ 2) *
        (cap + (cap + (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag))/2) / Den) *
        (ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)) ^ 2 *
          (1 - ENNReal.ofReal (8 * (ρ * Real.sqrt s / t)))⁻¹) +
      ENNReal.ofReal (uvPlaneChartCoef ρ s 0) *
        (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)) / ENNReal.ofReal (t ^ 2) ≤
      ENNReal.ofReal (δ * uvPlaneSeriesConst s t ρ a₁ Y) := by
  set r : ℝ := 8 * (ρ * Real.sqrt s / t) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have ht2 : ENNReal.ofReal (t ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have ht2' : ENNReal.ofReal (t ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 := uvPlaneChartCoef_nonneg hρ hs.le 0
  have hQ : ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag) ≤
      ENNReal.ofReal (14 * t^2 * s * Y * δ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left hmag (by positivity : 0 ≤ t^2 * (14 * s))]
  have hQ2 : (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)) / 2 ≤
      ENNReal.ofReal (7 * t^2 * s * Y * δ) := by
    refine ENNReal.div_le_of_le_mul (hQ.trans ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h1 : cap + (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)) / 2 ≤
      ENNReal.ofReal ((a₁ + 7 * t^2 * s * Y) * δ) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hcap hQ2
  have h2 : (cap + (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)) / 2) / Den ≤
      ENNReal.ofReal (4 * ((a₁ + 7 * t^2 * s * Y) * δ)) := by
    rw [div_eq_mul_inv]
    calc _ ≤ ENNReal.ofReal ((a₁ + 7 * t^2 * s * Y) * δ) * 4 := by
          refine mul_le_mul' h1 ?_
          calc Den⁻¹ ≤ ((4 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr hDen
            _ = 4 := inv_inv _
      _ = _ := by
          rw [mul_comm, ENNReal.ofReal_mul (p := 4) (q := (a₁ + 7 * t^2 * s * Y) * δ)
            (by norm_num)]
          norm_num
  have h3 : cap + (cap + (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)) / 2) / Den ≤
      ENNReal.ofReal ((a₁ + 4 * (a₁ + 7 * t^2 * s * Y)) * δ) := by
    have e : (a₁ + 4 * (a₁ + 7 * t^2 * s * Y)) * δ =
        a₁ * δ + 4 * ((a₁ + 7 * t^2 * s * Y) * δ) := by ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hcap h2
  have hgeo : ENNReal.ofReal r ^ 2 * (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (r ^ 2 / (1 - r)) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (p := r ^ 2) (q := (1 - r)⁻¹) (by positivity),
      ENNReal.ofReal_pow hr0, ENNReal.ofReal_inv_of_pos (by linarith : 0 < 1 - r),
      ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]
  have hcar : ENNReal.ofReal (uvPlaneChartCoef ρ s 0) *
        (ENNReal.ofReal (t^2) * ENNReal.ofReal (14*s*mag)) / ENNReal.ofReal (t ^ 2) =
      ENNReal.ofReal (uvPlaneChartCoef ρ s 0 * (14 * s * mag)) := by
    rw [ENNReal.ofReal_mul hc0, div_eq_mul_inv]
    calc _ = ENNReal.ofReal (uvPlaneChartCoef ρ s 0) * ENNReal.ofReal (14 * s * mag) *
          (ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (t ^ 2))⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel ht2 ht2', mul_one]
  rw [hgeo, hcar]
  calc _ ≤ ENNReal.ofReal ((s⁻¹) ^ 2) * ENNReal.ofReal ((a₁ + 4 * (a₁ + 7 * t^2 * s * Y)) * δ) *
        ENNReal.ofReal (r ^ 2 / (1 - r)) +
      ENNReal.ofReal (uvPlaneChartCoef ρ s 0 * (14 * s * (Y * δ))) := by
        refine add_le_add (by gcongr) ?_
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmag (by positivity)) hc0
    _ = _ := by
        have hq : 0 ≤ r ^ 2 / (1 - r) := div_nonneg (by positivity) (by linarith)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold uvPlaneSeriesConst
        ring

end TiltedIsing.Impl.RG.Packet3
