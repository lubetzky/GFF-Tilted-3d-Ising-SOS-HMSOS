-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardCalibration
import TiltedIsing.Impl.Reference.C3WardFreeCalibration
import all TiltedIsing.Impl.Reference.C3WardMultiplierAnalytic
import all TiltedIsing.Impl.Reference.C3WardSelectedMixedZeroStop
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.Tactic

/-! # Holomorphy of both tested Ward multipliers

The canonical integral uses dimensionless coupling. The selected
multiplier then restores the physical determinant and the two
initial density calibrations of the proof of Proposition 5.50 [`thm:sharp-source-flow`].
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The opposite-label Gaussian Ward integral is holomorphic in the
dimensionless coupling on every smaller unit disc. -/
theorem packet7C3WardMixedMultiplier_tested_analytic
    (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    let b := ((4 * Real.pi : ℝ) : ℂ)
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ p, φ p * gmt20WardSymbol b⁻¹ (b * z) p)
      (ball 0 r) := by
  intro b
  let v (p : ℝ × ℝ) : ℂ := (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ)
  have hv : Continuous v := by unfold v; fun_prop
  have hV (p : ℝ × ℝ) : ‖v p‖ ≤ 1 := by
    rw [show ‖v p‖ = Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) from
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hφv : Integrable (fun p => φ p * v p) :=
    (hφ.mul hv).integrable_of_hasCompactSupport (hc.mul_right)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hConst : AnalyticOnNhd ℂ (fun _ : ℂ => b⁻¹) (ball 0 r) := analyticOnNhd_const
  have H := (analyticOnNhd_id.mul hConst).mul
    (analyticOnNhd_integral_wardDenominator (fun p => φ p * v p) v hφv hv.measurable hV hr hr₁)
  refine H.congr isOpen_ball fun z _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with p
  have he : b⁻¹ * (b*z*v p) = z*v p := by
    calc
      b⁻¹ * (b * z * v p) = (b⁻¹ * b) * (z * v p) := by ring
      _ = z * v p := by rw [inv_mul_cancel₀ hb, one_mul]
  rw [gmt20WardSymbol]
  change z * b⁻¹ * (φ p * v p / (1 - (z * v p)^2)) =
    φ p * (-(b⁻¹ * -(b⁻¹ * (b * z * v p))) / (1 - (-(b⁻¹ * (b * z * v p)))^2))
  rw [he, neg_sq]
  ring

/-- The plane value of the tested Ward multiplier in original
coupling units, with independent calibration of both labels. The
Fourier test is in adapted momentum coordinates. -/
noncomputable def packet7C3WardTestedPlaneValue
    (G : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (ω₁ ω₂ : ℤˣ) (φ : (ℝ × ℝ) → ℂ) (g : ℂ) : ℂ :=
  let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
  let A := packet7C3Parameters G
  let Δ := (A.discriminant : ℂ)
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let τ := -g / (b * Δ)
  let n₁ := packet7C3WardInitialDensity G g ω₁
  let n₂ := packet7C3WardInitialDensity G g ω₂
  let d p := A.dispersion ω₁ (A.chart p)
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, φ p *
    (let v := V.adaptedPotentialFourier p
     if ω₁ = ω₂ then
       (b * Δ * n₁ ^ 2)⁻¹ / (1 - τ ^ 2 * v ^ 2) * (star (d p) / d p)
     else -(τ * v) / ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * v ^ 2)))

private theorem wardMixedMultiplier_calibrated_complex
    (G : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (hP : ReferenceLatticeWardHasGaussianWidth P 1) (g : ℂ) (ω₁ ω₂ : ℤˣ) (p : ℝ × ℝ) :
    let A := packet7C3Parameters G
    let Δ := (A.discriminant : ℂ)
    let τ := -g / (((4 * Real.pi : ℝ) : ℂ) * Δ)
    let n₁ := packet7C3WardInitialDensity G g ω₁
    let n₂ := packet7C3WardInitialDensity G g ω₂
    let v := P.adaptedPotentialFourier p
    let b := ((4 * Real.pi : ℝ) : ℂ)
    packet7C3WardLabelCalibration G g ω₁ * packet7C3WardLabelCalibration G g ω₂ *
        gmt20WardSymbol b⁻¹ (g / Δ) p =
      -(τ * v) / ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * v ^ 2)) := by
  intro A Δ τ n₁ n₂ v b
  let s : ℂ := (A.sqrtDisc : ℂ)
  have hsΔ : s ^ 2 = Δ := by rw [← Complex.ofReal_pow, A.sqrtDisc_sq]
  have hv : v = (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) := by
    rw [show v = P.adaptedPotentialFourier p from rfl, hP p]
    simp [referenceLatticeWardGaussianWidthWeight]
    congr 1
    ring
  change (s*n₁)⁻¹ * (s*n₂)⁻¹ * gmt20WardSymbol b⁻¹ (g / Δ) p = _
  rw [gmt20WardSymbol, ← hv]
  have ht : -(b⁻¹ * (g / Δ * v)) = τ * v := by
    dsimp only [τ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ht, mul_pow, ← hsΔ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Holomorphic germs for the actual native density readouts provide a
disc of nonzero calibration coefficients and holomorphy of the
tested plane values. The radius is chosen before the labels and tests. -/
theorem packet7C3WardTestedPlaneValue_analytic_of_initialDensity
    (G : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (hDensity : ∀ ω, AnalyticAt ℂ (fun g => packet7C3WardInitialDensity G g ω) 0) :
    ∃ r > 0, (∀ g ∈ ball (0 : ℂ) r, ∀ ω, packet7C3WardInitialDensity G g ω ≠ 0) ∧
      ∀ (ω₁ ω₂ : ℤˣ) (φ : (ℝ × ℝ) → ℂ), Continuous φ → HasCompactSupport φ →
        AnalyticOnNhd ℂ (packet7C3WardTestedPlaneValue G P ω₁ ω₂ φ) (ball 0 r) := by
  let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  let A := packet7C3Parameters G
  let Δ := (A.discriminant : ℂ)
  let b := ((4 * Real.pi : ℝ) : ℂ)
  let s : ℂ := A.sqrtDisc
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr A.discriminant_pos.ne'
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr A.sqrtDisc_pos.ne'
  have hloc (ω : ℤˣ) : ∀ᶠ g in 𝓝 (0 : ℂ),
      AnalyticAt ℂ (fun z => packet7C3WardInitialDensity G z ω) g ∧
        packet7C3WardInitialDensity G g ω ≠ 0 := by
    refine (hDensity ω).eventually_analyticAt.and ((hDensity ω).continuousAt.eventually_ne ?_)
    rw [packet7C3WardInitialDensity_zero]
    exact one_ne_zero
  obtain ⟨rPlus, hrPlus, hPlus⟩ := Metric.mem_nhds_iff.mp (hloc 1)
  obtain ⟨rMinus, hrMinus, hMinus⟩ := Metric.mem_nhds_iff.mp (hloc (-1))
  let r := min (min rPlus rMinus) (‖b * Δ‖ / 2)
  have hr : 0 < r := lt_min (lt_min hrPlus hrMinus) (div_pos (norm_pos_iff.mpr (mul_ne_zero hb hΔ)) (by norm_num))
  have hl (ω : ℤˣ) (g : ℂ) (hg : g ∈ ball 0 r) :
      AnalyticAt ℂ (fun z => packet7C3WardInitialDensity G z ω) g ∧
        packet7C3WardInitialDensity G g ω ≠ 0 := by
    rcases Int.units_eq_one_or ω with h | h
    · rw [h]
      exact hPlus (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hg)
    · rw [h]
      exact hMinus (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hg)
  refine ⟨r, hr, fun g hg ω => (hl ω g hg).2, ?_⟩
  intro ω₁ ω₂ φ hφ hc
  let z (g : ℂ) := g / (b * Δ)
  have hz : AnalyticOnNhd ℂ z (ball 0 r) := analyticOnNhd_id.div_const
  have hmap : MapsTo z (ball 0 r) (ball 0 (1 / 2)) := by
    intro g hg
    rw [mem_ball_zero_iff, show ‖z g‖ = ‖g‖ / ‖b * Δ‖ from norm_div _ _,
      div_lt_iff₀ (norm_pos_iff.mpr (mul_ne_zero hb hΔ))]
    exact ((mem_ball_zero_iff.mp hg).trans_le (min_le_right _ _)).trans_eq (by ring)
  have hcal (ω : ℤˣ) : AnalyticOnNhd ℂ (fun g => packet7C3WardLabelCalibration G g ω) (ball 0 r) :=
    (analyticOnNhd_const.mul (fun g hg => (hl ω g hg).1)).inv
      (fun g hg => mul_ne_zero hs (hl ω g hg).2)
  have hzEq (g : ℂ) : b * z g = g / Δ := by
    unfold z
    field_simp
  let I := (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹
  have hI : AnalyticOnNhd ℂ (fun _ : ℂ => I) (ball 0 r) := analyticOnNhd_const
  by_cases h : ω₁ = ω₂
  · subst ω₂
    have hv := (packet7C3WardSameMultiplier_tested_analytic V hV (decide (ω₁ = 1)) φ hφ hc
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)).comp hz hmap
    refine (hI.mul (((hcal ω₁).pow 2).mul hv)).congr isOpen_ball fun g _ => ?_
    change I * (packet7C3WardLabelCalibration G g ω₁ ^ 2 *
      ∫ p, φ p * packet7C3WardSameMultiplier V (b * z g) (decide (ω₁ = 1)) p) = _
    rw [hzEq, ← integral_const_mul, packet7C3WardTestedPlaneValue]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with p
    simp only [ite_true]
    rw [mul_left_comm, packet7C3WardSameMultiplier_calibrated]
  · have hv := (packet7C3WardMixedMultiplier_tested_analytic φ hφ hc
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)).comp hz hmap
    refine (hI.mul (((hcal ω₁).mul (hcal ω₂)).mul hv)).congr
      isOpen_ball fun g _ => ?_
    change I * ((packet7C3WardLabelCalibration G g ω₁ * packet7C3WardLabelCalibration G g ω₂) *
      ∫ p, φ p * gmt20WardSymbol b⁻¹ (b * z g) p) = _
    rw [hzEq, ← integral_const_mul, packet7C3WardTestedPlaneValue]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with p
    rw [ite_eq_right h, mul_left_comm, wardMixedMultiplier_calibrated_complex G V hV]

end TiltedIsing.Impl.Reference
