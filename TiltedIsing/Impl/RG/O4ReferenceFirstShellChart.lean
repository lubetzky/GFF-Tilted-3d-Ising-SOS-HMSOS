-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassCouplingSeries
public import TiltedIsing.Impl.RG.O4ReferencePhysicalWidthBounds
import all TiltedIsing.Impl.Reference.GMT17ReferenceDictionary
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Tactic

/-! # The first S5 shell as a dyadic extension of the UV band

The step from zero to one in S5 uses the unabsorbed covariance.
Halving the matching scale and increasing the UV depth by one
keeps the same torus modes and the same smooth bare interaction.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Halve the reference matching scale, retaining the adapted chart, the
determinant, the dispersion and the cutoff profile. -/
@[expose] noncomputable def o4HalfMatchingChart
    (D : AdaptedInfraredCutoffData) : AdaptedInfraredCutoffData :=
  let S : InfraredShellData := { D.shell with
    dStar := ⟨D.shell.dStar.val / 2, div_pos D.shell.dStar.property two_pos⟩
    chart_radius := by linarith [D.shell.chart_radius, D.shell.dStar.property]
    dStar_small := fun ω => by linarith [D.shell.dStar_small ω, D.shell.dStar.property]
    zero_separation := by linarith [D.shell.zero_separation, D.shell.dStar.property] }
  { D with
    shell := S
    adapted_chart_margin := by
      change 2 * (D.shell.dStar.val / 2) * ‖D.A.symm.toContinuousLinearMap‖ < _
      have h := mul_nonneg D.shell.dStar.property.le (norm_nonneg D.A.symm.toContinuousLinearMap)
      nlinarith only [h, D.adapted_chart_margin]
    adapted_separation_margin := by
      change 2 * (D.shell.dStar.val / 2) * ‖D.A.symm.toContinuousLinearMap‖ < _
      have h := mul_nonneg D.shell.dStar.property.le (norm_nonneg D.A.symm.toContinuousLinearMap)
      nlinarith only [h, D.adapted_separation_margin] }

/-- The halved chart preserves the bare coupling in determinant units. -/
theorem o4Det_halfMatchingChart (D : AdaptedInfraredCutoffData) :
    o4Det (o4HalfMatchingChart D) = o4Det D := rfl

/-- The smooth potential's dimensionless width is halved at the new
matching scale. A positive compact width interval stays positive and compact. -/
theorem o4PhysicalGaussianWidth_halfMatchingChart (D : AdaptedInfraredCutoffData) :
    o4PhysicalGaussianWidth (o4HalfMatchingChart D) = o4PhysicalGaussianWidth D / 2 := by
  simp only [o4PhysicalGaussianWidth, infraredScale, pow_zero, div_one,
    o4Det_halfMatchingChart]
  change (D.shell.dStar.val / 2) / _ = D.shell.dStar.val / _ / 2
  ring

/-- The UV carrier stays literally at the same radius after one extra shell. -/
theorem o4UVRadius_halfMatchingChart_succ (D : AdaptedInfraredCutoffData) (N : ℕ) :
    o4UVRadius (o4HalfMatchingChart D) (N+1) = o4UVRadius D N := by
  change (2 : ℝ)^(N+1) * (2 * (D.shell.dStar.val / 2)) =
    (2 : ℝ)^N * (2 * D.shell.dStar.val)
  rw [pow_succ]
  ring

/-- The isotropic reference parameters depend on the profile, which is
unchanged by moving the matching radius. -/
theorem gmt20MatchingParameters_halfMatchingChart (D : AdaptedInfraredCutoffData) :
    gmt20MatchingParameters (o4HalfMatchingChart D) = gmt20MatchingParameters D := rfl

/-- The covariance at the end of the first, unabsorbed S5 shell is the
extended UV band, in the common ambient mode basis. -/
theorem o4GaussianUVCovariance_extend_firstShell
    (D : AdaptedInfraredCutoffData) (N : ℕ) (L : ℝ)
    (i : Fin (irDim (o4UVRadius D N) L)) :
    let P := gmt20MatchingParameters D
    let b := o4UVRadius D N
    let t := (irEquiv b L).symm i
    let u := adaptedMode L t.1.val
    o4GaussianUVCovariance D N L i + P.shellCovariance b L N 0 i =
      (L : ℂ)^2 * ((P.irCutoff b 0 u - P.irCutoff b (N+1) u : ℝ) : ℂ) /
        P.dispersion t.2 (P.modeMomentum L t.1.val) := by
  intro P b t u
  change (L : ℂ)^2 * ((P.irCutoff b 0 u - P.irCutoff b N u : ℝ) : ℂ) /
    P.dispersion t.2 (P.modeMomentum L t.1.val) +
      P.shellCovariance b L N 0 i = _
  unfold GMT20Parameters.shellCovariance GMT20Parameters.absorbedShell GMT20Parameters.irShell
  simp only [mul_one, zero_mul, add_zero,
    div_one, Complex.ofReal_sub, ← add_div, ← mul_add, t, u]
  ring

end TiltedIsing.Impl.RG
