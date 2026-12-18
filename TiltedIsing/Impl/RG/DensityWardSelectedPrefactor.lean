-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardCanonicalPrefactor
public import TiltedIsing.Impl.Reference.NativeUVCalibrationHolomorphy
import TiltedIsing.Impl.Reference.C3WardMultiplierAnalytic
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

public section

open MeasureTheory Metric Set

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT20Parameters
open TiltedIsing.Impl.RG.Weak51

/-- The selected native calibration supplies one complex disc for the
equal-label Ward prefactor, uniformly across the selected charts. -/
theorem selectedTestedWardCanonicalPrefactor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ Q : GMT20WardTorusParameters, ∀ w : ℤˣ, ∃ A : ℂ → (ℝ × ℝ) → ℂ,
        (∀ g ∈ ball (0 : ℂ) r, Continuous (A g) ∧ A g 0 ≠ 0) ∧
        ∀ (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
          let χ : ℝ := ((w : ℤˣ) : ℤ)
          let ward g := ∫ p, φ p • (A g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))
          (∀ g, ward g = packet7C3WardTestedPlaneValue D Q w w (fun p => (φ p : ℂ)) g) ∧
            AnalyticOnNhd ℂ ward (ball 0 r) := by
  obtain ⟨d, hd, hCalibration⟩ := selectedNativeInitialCalibration_analyticOnNhd_on_disc P
  let B : ℝ := 4 * Real.pi
  let r := min d (B * s.val^2 / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨r, lt_min hd (by positivity [s.property]), ?_⟩
  intro i D Q
  let G := packet7C3Parameters D
  let Δ : ℂ := G.discriminant
  let β : ℂ := B
  have hβ : β ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr G.discriminant_pos.ne'
  have hScale : s.val^2 ≤ G.discriminant :=
    G.sqrtDisc_sq ▸ pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
  have hCap : r ≤ ‖β * Δ‖ / 2 := by
    have hβNorm : ‖β‖ = B := Complex.norm_real _ |>.trans (Real.norm_of_nonneg hB.le)
    have hΔNorm : ‖Δ‖ = G.discriminant :=
      Complex.norm_real _ |>.trans (Real.norm_of_nonneg G.discriminant_pos.le)
    rw [norm_mul, hβNorm, hΔNorm]
    exact (min_le_right ..).trans (by gcongr)
  have hSub : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball (min_le_left ..)
  have hNZ w g (hg : g ∈ ball (0 : ℂ) r) : packet7C3WardInitialDensity D g w ≠ 0 :=
    (hCalibration i w).2 g (hSub hg)
  apply testedWardCanonicalPrefactor_on_disc D Q hCap hNZ
  intro w φ hφ hCompact
  let z (g : ℂ) := g / (β * Δ)
  have hz : AnalyticOnNhd ℂ z (ball 0 r) := analyticOnNhd_id.div_const
  have hMap : MapsTo z (ball 0 r) (ball 0 (1/2)) := by
    intro g hg
    rw [mem_ball_zero_iff, show ‖z g‖ = ‖g‖ / ‖β * Δ‖ from norm_div _ _,
      div_lt_iff₀ (norm_pos_iff.mpr (mul_ne_zero hβ hΔ))]
    exact ((mem_ball_zero_iff.mp hg).trans_le hCap).trans_eq (by ring)
  let V := referenceLatticeWardWithGaussianWidth Q 1 zero_lt_one
  have hV := referenceLatticeWardWithGaussianWidth_hasWidth Q 1 zero_lt_one
  have hTest := (packet7C3WardSameMultiplier_tested_analytic V hV (decide (w = 1))
    φ hφ hCompact (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)).comp hz hMap
  have hDensity : AnalyticOnNhd ℂ (fun g => packet7C3WardInitialDensity D g w) (ball 0 r) :=
    (hCalibration i w).1.mono hSub
  have hCal : AnalyticOnNhd ℂ (fun g => packet7C3WardLabelCalibration D g w) (ball 0 r) :=
    (analyticOnNhd_const.mul hDensity).inv
      (fun g hg => mul_ne_zero (Complex.ofReal_ne_zero.mpr G.sqrtDisc_pos.ne') (hNZ w g hg))
  let I : ℂ := ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹
  have hI : AnalyticOnNhd ℂ (fun _ : ℂ => I) (ball 0 r) := analyticOnNhd_const
  refine (hI.mul ((hCal.pow 2).mul hTest)).congr isOpen_ball (fun g _ => ?_)
  change I * (packet7C3WardLabelCalibration D g w ^ 2 *
    ∫ p, φ p * packet7C3WardSameMultiplier V (β * z g) (decide (w = 1)) p) = _
  have hArg : β * z g = g / Δ := by unfold z; field_simp
  rw [hArg, ← integral_const_mul, packet7C3WardTestedPlaneValue]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [ite_true]
  rw [mul_left_comm, packet7C3WardSameMultiplier_calibrated]

end TiltedIsing.Impl.Reference.Packet7R1
