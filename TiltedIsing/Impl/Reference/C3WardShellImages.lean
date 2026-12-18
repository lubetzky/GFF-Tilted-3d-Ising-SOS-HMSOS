-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardShellGevrey
public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import all TiltedIsing.Impl.Reference.C3WardShellGevrey
import TiltedIsing.Impl.Reference.C3WardCalibration
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import Mathlib.Tactic

/-! # The dressed C.3 shell in original length units -/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The absorbed multiplier is the unit multiplier at momentum scale
(s=c2^{-(j+1)}), with the selected chiral denominator's factor `sqrtDisc`. -/
theorem packet7C3_shellMultiplier_eq_dressedUnit
    (G : AdaptedInfraredCutoffData) (c : ℝ) (hc : 0 < c)
    (j : ℕ) (z : ℂ) (chirality : ℤˣ) (q : ℝ × ℝ) :
    let P := packet7C3Parameters G
    let s := c / (2 * (2 : ℝ)^j)
    P.shellMultiplier c j z chirality q =
      ((s * P.sqrtDisc : ℝ) : ℂ)⁻¹ *
        packet7C3DressedUnitMultiplier z (decide (chirality = 1)) (s⁻¹ • q) := by
  intro P s
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : momentumNorm (s⁻¹ • q) = s⁻¹ * planeNorm q :=
    momentumNorm_scale q _ (inv_pos.mpr hs)
  have hc₀ : P.irCutoff c j q = GMT17Native.chartProfile (momentumNorm (s⁻¹ • q)) := by
    rw [hq]
    unfold irCutoff irProfile
    change GMT17Native.chartProfile _ = GMT17Native.chartProfile _
    congr 1
    dsimp [s]
    field_simp
  have hc₁ : P.irCutoff c (j+1) q = GMT17Native.chartProfile (2 * momentumNorm (s⁻¹ • q)) := by
    rw [hq]
    unfold irCutoff irProfile
    change GMT17Native.chartProfile _ = GMT17Native.chartProfile _
    congr 1
    dsimp [s]
    rw [pow_succ]
    field_simp
  let w := decide (chirality = 1)
  have hD : P.dispersion chirality (P.chart q) =
      ((s * P.sqrtDisc : ℝ) : ℂ) * referenceDensityShellDispersion w (s⁻¹ • q) := by
    rw [packet7C3WardDispersion_chart_eq_shellDispersion,
      referenceDensityShellDispersion_eq_linearMap, map_smul]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp
  have hf : P.irShell c j q = nativeUVC3ProfileCutoff 0 (s⁻¹ • q) := by
    rw [irShell, hc₀, hc₁]
    norm_num [nativeUVC3ProfileCutoff]
  rw [GMT20Parameters.shellMultiplier, absorbedShell, hD, hf, hc₀, packet7C3DressedUnitMultiplier,
    nativeUVC3ShellPropagator_eq_quotient]
  change _ / (_ * referenceDensityShellDispersion w (s⁻¹ • q)) = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- In original length units the planar bound has the correct dimensional
factor `s / sqrtDisc`. The constants precede the chart, radius and depth. -/
theorem packet7C3_shellMultiplier_inverse_fourier_decay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (G : AdaptedInfraredCutoffData) (c : ℝ),
      0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (chirality : ℤˣ) (x : ℝ × ℝ),
      let P := packet7C3Parameters G
      let s := c / (2 * (2 : ℝ)^j)
      ‖shellInverseFourierInterpolation (P.shellMultiplier c j z chirality) x‖ ≤
        (C * s / P.sqrtDisc) * Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C,a,hC,ha,H⟩ := packet7C3DressedUnitMultiplier_inverse_fourier_decay
  refine ⟨C,a,hC,ha,?_⟩
  intro G c hc j z hz chirality x P s
  let F := packet7C3DressedUnitMultiplier z (decide (chirality = 1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hF : P.shellMultiplier c j z chirality =
      fun q => ((s * P.sqrtDisc : ℝ) : ℂ)⁻¹ * F (s⁻¹ • q) :=
    funext (packet7C3_shellMultiplier_eq_dressedUnit G c hc j z chirality)
  have hscale :
      shellInverseFourierInterpolation (P.shellMultiplier c j z chirality) x =
        ((s / P.sqrtDisc : ℝ) : ℂ) *
          shellInverseFourierInterpolation F (s • x) := by
    have h := shellInverseFourierInterpolation_rescale (P.shellMultiplier c j z chirality) s hs x
    have h' : (fun q => (s : ℂ) * P.shellMultiplier c j z chirality (s • q)) =
        fun q => (P.sqrtDisc : ℂ)⁻¹ * F q := by
      funext q
      rw [hF]
      simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, Complex.ofReal_mul, mul_inv_rev]
      have hcs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      calc
        _ = (P.sqrtDisc : ℂ)⁻¹ * (((s : ℂ)⁻¹ * (s : ℂ)) * F q) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hcs, one_mul]
    rw [h, h', shellInverseFourierInterpolation_const_mul]
    simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hs P.sqrtDisc_pos)]
  have h := H z hz (decide (chirality = 1)) (s • x)
  rw [show momentumNorm (s • x) = s * momentumNorm x from momentumNorm_scale x s hs] at h
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hs.le P.sqrtDisc_pos.le)).trans_eq ?_
  ring

/-- The native finite shell is exactly the antiperiodic image series of
the dressed planar multiplier. -/
theorem packet7C3_positionPropagator_eq_image
    (G : AdaptedInfraredCutoffData) (c : ℝ) (hc : 0 < c)
    (L : ℝ) (hL : 0 < L) (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (chirality : ℤˣ) (x : ℝ × ℝ) :
    let P := packet7C3Parameters G
    P.positionPropagator c L j z chirality x =
      ∑' n : ℤ × ℤ, imageSign n * shellInverseFourierInterpolation (P.shellMultiplier c j z chirality)
        (x - (L * (n.1 : ℝ), L * (n.2 : ℝ))) := by
  intro P
  let s := c / (2 * (2 : ℝ)^j)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨A,B,hA,hB,H⟩ := wardDressedUnit_jets (decide (chirality = 1))
  have hF : P.shellMultiplier c j z chirality = fun q => ((s * P.sqrtDisc : ℝ) : ℂ)⁻¹ *
      packet7C3DressedUnitMultiplier z (decide (chirality = 1)) (s⁻¹ • q) :=
    funext (packet7C3_shellMultiplier_eq_dressedUnit G c hc j z chirality)
  have hdiff : ContDiff ℝ ∞ (P.shellMultiplier c j z chirality) := by
    rw [hF]
    exact contDiff_const.mul ((H z hz).1.comp (contDiff_id.const_smul _))
  exact P.positionPropagator_eq_image c hc hL j z chirality hdiff x

end TiltedIsing.Impl.Reference
