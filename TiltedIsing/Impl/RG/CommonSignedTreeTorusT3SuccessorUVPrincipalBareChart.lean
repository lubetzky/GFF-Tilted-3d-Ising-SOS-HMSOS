-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalBareStencil
public import TiltedIsing.Impl.RG.FirstStepFamilyMovingSupport
import Mathlib.Tactic

/-! # Moving support at the physical bare principal stencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open MeasureTheory Lozenge Transfer
open scoped InnerProductSpace

/-- The support radius in Euclidean momentum is at most twice the
source-family support radius measured in the product norm. The
strict chart margin ensures that the lifted displacement is the
centered torus displacement. -/
theorem uvPrincipalBareCutoff_zero_of_supportRadius
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) {R : ℝ}
    (hR : 2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val) ≤ R)
    (hπ : R < Real.pi) (k : ℝ × ℝ) :
    (∀ v, R < momentumNorm (physicalTorusChartDifference k
      (Complex.equivRealProd (F.source.chart.p v)))) →
      physicalDispersionCutoff (sourceFastSetup F z) k = 0 := by
  intro hout
  by_contra hne
  obtain ⟨t, m, n, ht, hnear⟩ := firstStepFamilyMoving_support_lift F z k hne
  obtain ⟨v, hv⟩ : ∃ v, ‖t - Complex.equivRealProd (F.source.chart.p v)‖ ≤
      firstStepFamilyMovingSupportConstant F.source * F.s₀.val := by
    rcases hnear with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  let p := Complex.equivRealProd (F.source.chart.p v)
  let q := t - p
  have hq : momentumNorm q ≤ R := calc
    _ ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
    _ ≤ 2 * ‖q‖ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _)
    _ ≤ R := (mul_le_mul_of_nonneg_left hv (by norm_num)).trans hR
  have hqnorm : ‖q‖ < Real.pi := (momentumProductNorm_le q).trans_lt (hq.trans_lt hπ)
  have hq₁ : |q.1| < Real.pi := calc
    _ ≤ ‖q‖ := by simpa only [Prod.norm_def, Real.norm_eq_abs] using le_max_left ‖q.1‖ ‖q.2‖
    _ < _ := hqnorm
  have hq₂ : |q.2| < Real.pi := calc
    _ ≤ ‖q‖ := by simpa only [Prod.norm_def, Real.norm_eq_abs] using le_max_right ‖q.1‖ ‖q.2‖
    _ < _ := hqnorm
  have ht' : k = (p + q) + (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ)) := by
    rw [ht, show p + q = t by dsimp [q]; abel]
  have hdisp : physicalTorusChartDifference k p = q := by
    rw [ht', physicalTorusChartDifference_addPeriod, physicalTorusChartDifference_add_interior_shell
      p q (abs_lt.mp hq₁).1 (abs_lt.mp hq₁).2 (abs_lt.mp hq₂).1 (abs_lt.mp hq₂).2]
  have h := hout v
  change R < momentumNorm (physicalTorusChartDifference k p) at h
  rw [hdisp] at h
  exact (not_lt_of_ge hq) h

/-- Both bare stencil Gram factors are of order (s_0) on the
supplied member when the common bare chart margin contains the support. -/
theorem uvPrincipalBareStencil_gram_of_supportRadius
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (w : LiquidHoneycombWeights) (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (hinside : ∀ v, ‖Complex.equivRealProd (F.source.chart.p v)‖ +
      2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val) < Real.pi) :
    let μ := fatPatternMomentumMeasure
    let M := torusFirstStepModeCoordinates
    let A (x b : HexCoord) := torusFirstTreesWhiteSiteGauge y x *
      dressedSourceFastSpatialMatrixElement F z (M x - M b) * torusFirstTreesBlackSiteGauge y b
    let R := 2 * (firstStepFamilyMovingSupportConstant F.source * F.s₀.val)
    let B := 16 * R^2 / (2*Real.pi)^2
    ∃ U W : HexCoord → Lp ℂ 2 μ,
      (∀ x, ‖U x‖ ≤ Real.sqrt B) ∧ (∀ b, ‖W b‖ ≤ Real.sqrt B) ∧
      ∀ x b, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight w d * y d * A (x + honeycombOffset d) b) =
        (if x = b then 1 else 0) + ⟪U x,W b⟫_ℂ := by
  intro μ M A R B
  let p (v : Fin 2) := Complex.equivRealProd (F.source.chart.p v)
  have hR : 0 ≤ R := mul_nonneg (by norm_num)
    (mul_nonneg (add_nonneg (dressedSourceChartControl F.source).matrixBound_pos.le
      (dressedSourcePointEstimate F.source).pointBound_pos.le) F.s₀.property.le)
  have hπ : R < Real.pi := (le_add_of_nonneg_left (norm_nonneg (p 0))).trans_lt (hinside 0)
  exact uvPrincipalBareStencil_gram_of_cutoffSupport F z w hμ y hy₀ hy₁ hy₂ p hR hinside
    (uvPrincipalBareCutoff_zero_of_supportRadius F z le_rfl hπ)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
