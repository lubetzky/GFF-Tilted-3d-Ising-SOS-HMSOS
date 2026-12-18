-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeIdentity
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeError

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Localized second-moment coordinate error

The source estimate `eq:coordinate-error-second-moment`,
§6.1 [`sec:quantitative-coordinate-change`]. This node applies the chart error bound to the
centered height of the fixed physical Palm lift. The event is the source's localization event
expressed by the vanishing of the interpolating test along chart fibers outside its ball.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped ContDiff

/-- The centered height `g(t)` for a physical Palm matching and its stationary slope. -/
noncomputable def coordinateChangeCenteredHeight
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (t : DiagonalPoint) : ℝ :=
  diagonalLiftHeight M t + (coordinateChangeAlpha L).1 * t.1 +
    (coordinateChangeAlpha L).2 * t.2

/-- The source localization event at radius `R`: outside the ball, every point on the chart
segment from `At` to `At + e g(t)` misses the support of `F`. This is the preimage-localization
condition in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`], written pointwise on the interpolation fibers. -/
def coordinateChangeErrorLocalizationEvent
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (k R : ℝ) : Prop :=
  ∀ t : DiagonalPoint,
    t ∉ Metric.closedBall (0 : DiagonalPoint) R →
      (∀ r ∈ Set.uIcc (0 : ℝ) (coordinateChangeCenteredHeight L M t),
        F (coordinateChangeRescale k
          (coordinateChangePhysicalBase (coordinateChangeAlpha L) t r)) = 0) ∧
      F (coordinateChangeRescale k
        (coordinateChangeLinearBase (coordinateChangeAlpha L) t)) = 0

private theorem coordinateChange_errorDensity_integrable
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k : ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    Integrable (coordinateChangeDiagonalSignedVolumeDensity M
      (coordinateChangeAlpha L) F k) volume := by
  have hρsum := lozengeOrientationDensity_sum L
  have hρ : 0 < 1 - (coordinateChangeAlpha L).1 - (coordinateChangeAlpha L).2 := by
    change 0 < 1 - lozengeOrientationDensity L 0 - lozengeOrientationDensity L 1
    rw [← hρsum]
    have hpos : 0 < lozengeOrientationDensity L 2 := by
      simpa [lozengeOrientationDensity] using L.density_positive 2
    nlinarith [hpos]
  have hphysical := coordinateChangePhysicalSignedVolumeDensity_integrable
    M (coordinateChangeAlpha L) F k hF hcompact hk
  have hchart : Integrable
      (fun p : DiagonalPoint × ℝ => coordinateChangePhysicalSignedVolumeDensity M
        (coordinateChangeAlpha L) F k (coordinateChangePhysicalProdChart
          (coordinateChangeAlpha L) p)) volume := by
    exact (coordinateChangePhysicalProdChart_measurePreserving
      (coordinateChangeAlpha L)).integrable_comp_of_integrable hphysical
  have hpull := coordinateChangePhysicalSignedVolumeDensity_pullback_ae
    M hM.1 (coordinateChangeAlpha L) F k hρ
  exact hchart.congr hpull

private theorem coordinateChangeCenteredHeight_continuous
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) :
    Continuous (coordinateChangeCenteredHeight L M) := by
  unfold coordinateChangeCenteredHeight
  have hheight := diagonalLiftHeight_continuous_forVolume M
  have hfirst : Continuous (fun t : DiagonalPoint =>
      (coordinateChangeAlpha L).1 * t.1) := continuous_const.mul continuous_fst
  have hsecond : Continuous (fun t : DiagonalPoint =>
      (coordinateChangeAlpha L).2 * t.2) := continuous_const.mul continuous_snd
  exact (hheight.add hfirst).add hsecond

private theorem coordinateChangeCenteredHeight_sq_integrableOn
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (R : ℝ) :
    IntegrableOn (fun t : DiagonalPoint =>
      |coordinateChangeCenteredHeight L M t| ^ 2)
      (Metric.closedBall (0 : DiagonalPoint) R) volume := by
  have hc : Continuous (fun t : DiagonalPoint =>
      |coordinateChangeCenteredHeight L M t| ^ 2) := by
    exact ((coordinateChangeCenteredHeight_continuous L M).abs).pow 2
  exact hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : DiagonalPoint) R)

private theorem coordinateChangeDiagonalSlice_integrable
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (F : DiagonalPoint → ℝ) (k R : ℝ)
    (hF : Continuous F) (hE : coordinateChangeErrorLocalizationEvent L M F k R) :
    Integrable (fun t : DiagonalPoint =>
      coordinateChangeDiagonalSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t) volume := by
  have hcont : Continuous (fun t : DiagonalPoint =>
      coordinateChangeDiagonalSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t) := by
    unfold coordinateChangeDiagonalSlice
    change Continuous (fun t : DiagonalPoint => k⁻¹ ^ 2 *
      coordinateChangeCenteredHeight L M t *
        F (coordinateChangeRescale k (coordinateChangeLinearBase
          (coordinateChangeAlpha L) t)) )
    have harg : Continuous (fun t : DiagonalPoint =>
        coordinateChangeRescale k (coordinateChangeLinearBase
          (coordinateChangeAlpha L) t)) := by
      fun_prop [coordinateChangeRescale, coordinateChangeLinearBase]
    exact (continuous_const.mul (coordinateChangeCenteredHeight_continuous L M)).mul
      (hF.comp harg)
  have hsupp : Function.support (fun t : DiagonalPoint =>
      coordinateChangeDiagonalSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t) ⊆
      Metric.closedBall (0 : DiagonalPoint) R := by
    intro t ht
    by_contra hball
    have hzero := (hE t hball).2
    have hne : coordinateChangeDiagonalSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t ≠ 0 := by
      simpa [Function.mem_support] using ht
    unfold coordinateChangeDiagonalSlice coordinateChangeCenteredHeight at hne
    rw [hzero] at hne
    simp at hne
  have hcompact : HasCompactSupport (fun t : DiagonalPoint =>
      coordinateChangeDiagonalSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : DiagonalPoint) R) hsupp
  exact hcont.integrable_of_hasCompactSupport hcompact

private theorem coordinateChangePhysicalSlice_integrable
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k R : ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    Integrable (fun t : DiagonalPoint =>
      coordinateChangeVolumeSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t) volume := by
  have h3 := coordinateChange_errorDensity_integrable L M hM F k hF hcompact hk
  have houter := h3.integral_prod_left
  have heq : (fun t : DiagonalPoint =>
      coordinateChangeVolumeSlice (coordinateChangeAlpha L)
        (coordinateChangeCenteredHeight L M) F k t) =
      fun t => k⁻¹ ^ 2 * ∫ r : ℝ,
        coordinateChangeDiagonalSignedVolumeDensity M (coordinateChangeAlpha L) F k
          (t, r) := by
    funext t
    unfold coordinateChangeVolumeSlice coordinateChangeCenteredHeight
    rw [← coordinateChangeDiagonalSignedVolumeDensity_lineIntegral
      M (coordinateChangeAlpha L) t F k hF hcompact hk]
  have hscaled : Integrable (fun t : DiagonalPoint => k⁻¹ ^ 2 *
      ∫ r : ℝ, coordinateChangeDiagonalSignedVolumeDensity M
        (coordinateChangeAlpha L) F k (t, r)) volume := by
    exact houter.const_mul (k⁻¹ ^ 2)
  exact hscaled.congr (Filter.Eventually.of_forall fun t => (congrFun heq t).symm)

/-- Continuous-test form of the coordinate-error estimate. This helper is used for the fixed
Lipschitz modes, whose compactly supported representatives need not be smooth. -/
theorem eq_coordinate_error_second_moment_of_continuous
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k Ctest Cloc : ℝ)
    (hF : Continuous F) (hcompact : HasCompactSupport F)
    (hzero : ∫ x, F x = 0) (hk : 0 < k)
    (hCtest : 0 ≤ Ctest) (hCloc : 0 ≤ Cloc)
    (hLip : ∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|)
    (hE : coordinateChangeErrorLocalizationEvent L M F k (Cloc * k)) :
    |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤
      Ctest / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) (Cloc * k),
        |coordinateChangeCenteredHeight L M t| ^ 2 := by
  let α := coordinateChangeAlpha L
  let g := coordinateChangeCenteredHeight L M
  have hphysical := coordinateChangePhysicalSlice_integrable
    L M hM F k (Cloc * k) hF hcompact hk
  have hdiagonal := coordinateChangeDiagonalSlice_integrable
    L M F k (Cloc * k) hF hE
  have herr : IntegrableOn
      (fun t : DiagonalPoint => coordinateChangeChartSliceError α g F k t)
      (Metric.closedBall (0 : DiagonalPoint) (Cloc * k)) volume := by
    exact (hphysical.sub hdiagonal).integrableOn
  have hG := coordinateChangeCenteredHeight_sq_integrableOn L M (Cloc * k)
  have hlocal : ∀ t, t ∉ Metric.closedBall (0 : DiagonalPoint) (Cloc * k) →
      coordinateChangeChartSliceError α g F k t = 0 := by
    intro t ht
    rcases hE t ht with ⟨hvol, href⟩
    have hvol' : ∫ r in (0 : ℝ)..g t,
        F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with r hr
      exact hvol r (Set.uIoc_subset_uIcc hr)
    have hslice : coordinateChangeVolumeSlice α g F k t = 0 := by
      simp [coordinateChangeVolumeSlice, hvol']
    have hdiag : coordinateChangeDiagonalSlice α g F k t = 0 := by
      simp [coordinateChangeDiagonalSlice, α, g, coordinateChangeCenteredHeight, href]
    simp [coordinateChangeChartSliceError, hslice, hdiag]
  have hbound := coordinateChangeChartError_localized_bound
    α g F k Ctest (Cloc * k) hk hCtest hF hLip
    hphysical hdiagonal herr hG hlocal
  have hst := st_cc_volume_of_continuous L M hM F k hF hcompact hzero hk
  have hchartI : coordinateChangeChartPhysicalIntegral α g F k =
      coordinateChangePhysicalBaseIntegral M α F k := by
    have hinner :
        ∫ t : DiagonalPoint, ∫ r in (0 : ℝ)..g t,
          F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) =
        ∫ t : DiagonalPoint,
          ∫ r in (0 : ℝ)..(diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
            F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [g, coordinateChangeCenteredHeight, α]
    have hchart : coordinateChangeChartPhysicalIntegral α g F k =
        coordinateChangeOrientedRegionIntegral M α F k := by
      unfold coordinateChangeChartPhysicalIntegral coordinateChangeVolumeSlice
      rw [integral_const_mul]
      unfold coordinateChangeOrientedRegionIntegral
      exact congrArg (fun x : ℝ => k⁻¹ ^ 2 * x) hinner
    exact hchart.trans hst.1.symm
  have hchartX : coordinateChangeChartDiagonalIntegral α g F k =
      coordinateChangeReferenceIntegral M α F k := by
    have hinner :
        ∫ t : DiagonalPoint, g t *
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) =
        ∫ t : DiagonalPoint,
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2) *
            F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [g, coordinateChangeCenteredHeight, α]
    calc
      coordinateChangeChartDiagonalIntegral α g F k =
          k⁻¹ ^ 2 * ∫ t : DiagonalPoint, g t *
            F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) := by
        unfold coordinateChangeChartDiagonalIntegral coordinateChangeDiagonalSlice
        have hfun : (fun t : DiagonalPoint => k⁻¹ ^ 2 * g t *
            F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) =
            fun t => k⁻¹ ^ 2 * (g t *
              F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) := by
          funext t
          ring
        rw [hfun, integral_const_mul]
      _ = coordinateChangeReferenceIntegral M α F k := by
        unfold coordinateChangeReferenceIntegral
        exact congrArg (fun x : ℝ => k⁻¹ ^ 2 * x) hinner
  rw [← hchartI, ← hchartX]
  exact hbound

/-- Eq. (6.7) [`eq:coordinate-error-second-moment`].
On the source localization event, the difference between the physical signed-volume integral
and `X_k(F ∘ A)` is bounded by the local second moment of the centered height. `hLip` is the
uniform C¹ test-family bound in the max-coordinate metric. -/
theorem eq_coordinate_error_second_moment
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k Ctest Cloc : ℝ)
    (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F)
    (hzero : ∫ x, F x = 0) (hk : 0 < k)
    (hCtest : 0 ≤ Ctest) (hCloc : 0 ≤ Cloc)
    (hLip : ∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|)
    (hE : coordinateChangeErrorLocalizationEvent L M F k (Cloc * k)) :
    |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤
      Ctest / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) (Cloc * k),
        |coordinateChangeCenteredHeight L M t| ^ 2 := by
  let α := coordinateChangeAlpha L
  let g := coordinateChangeCenteredHeight L M
  have hphysical := coordinateChangePhysicalSlice_integrable
    L M hM F k (Cloc * k) hF.continuous hcompact hk
  have hdiagonal := coordinateChangeDiagonalSlice_integrable
    L M F k (Cloc * k) hF.continuous hE
  have herr : IntegrableOn
      (fun t : DiagonalPoint => coordinateChangeChartSliceError α g F k t)
      (Metric.closedBall (0 : DiagonalPoint) (Cloc * k)) volume := by
    exact (hphysical.sub hdiagonal).integrableOn
  have hG := coordinateChangeCenteredHeight_sq_integrableOn L M (Cloc * k)
  have hlocal : ∀ t, t ∉ Metric.closedBall (0 : DiagonalPoint) (Cloc * k) →
      coordinateChangeChartSliceError α g F k t = 0 := by
    intro t ht
    rcases hE t ht with ⟨hvol, href⟩
    have hvol' : ∫ r in (0 : ℝ)..g t,
        F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with r hr
      exact hvol r (Set.uIoc_subset_uIcc hr)
    have hslice : coordinateChangeVolumeSlice α g F k t = 0 := by
      simp [coordinateChangeVolumeSlice, hvol']
    have hdiag : coordinateChangeDiagonalSlice α g F k t = 0 := by
      simp [coordinateChangeDiagonalSlice, α, g, coordinateChangeCenteredHeight, href]
    simp [coordinateChangeChartSliceError, hslice, hdiag]
  have hbound := coordinateChangeChartError_localized_bound
    α g F k Ctest (Cloc * k) hk hCtest hF.continuous hLip
    hphysical hdiagonal herr hG hlocal
  have hst := st_cc_volume L M hM F k hF hcompact hzero hk
  have hchartI : coordinateChangeChartPhysicalIntegral α g F k =
      coordinateChangePhysicalBaseIntegral M α F k := by
    have hinner :
        ∫ t : DiagonalPoint, ∫ r in (0 : ℝ)..g t,
          F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) =
        ∫ t : DiagonalPoint,
          ∫ r in (0 : ℝ)..(diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2),
            F (coordinateChangeRescale k (coordinateChangePhysicalBase α t r)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [g, coordinateChangeCenteredHeight, α]
    have hchart : coordinateChangeChartPhysicalIntegral α g F k =
        coordinateChangeOrientedRegionIntegral M α F k := by
      unfold coordinateChangeChartPhysicalIntegral coordinateChangeVolumeSlice
      rw [integral_const_mul]
      unfold coordinateChangeOrientedRegionIntegral
      exact congrArg (fun x : ℝ => k⁻¹ ^ 2 * x) hinner
    exact hchart.trans hst.1.symm
  have hchartX : coordinateChangeChartDiagonalIntegral α g F k =
      coordinateChangeReferenceIntegral M α F k := by
    have hinner :
        ∫ t : DiagonalPoint, g t *
          F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) =
        ∫ t : DiagonalPoint,
          (diagonalLiftHeight M t + α.1 * t.1 + α.2 * t.2) *
            F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp [g, coordinateChangeCenteredHeight, α]
    calc
      coordinateChangeChartDiagonalIntegral α g F k =
          k⁻¹ ^ 2 * ∫ t : DiagonalPoint, g t *
            F (coordinateChangeRescale k (coordinateChangeLinearBase α t)) := by
        unfold coordinateChangeChartDiagonalIntegral coordinateChangeDiagonalSlice
        have hfun : (fun t : DiagonalPoint => k⁻¹ ^ 2 * g t *
            F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) =
            fun t => k⁻¹ ^ 2 * (g t *
              F (coordinateChangeRescale k (coordinateChangeLinearBase α t))) := by
          funext t
          ring
        rw [hfun, integral_const_mul]
      _ = coordinateChangeReferenceIntegral M α F k := by
        unfold coordinateChangeReferenceIntegral
        exact congrArg (fun x : ℝ => k⁻¹ ^ 2 * x) hinner
  rw [← hchartI, ← hchartX]
  exact hbound

/-! ### Statement — `eq:coordinate-error-second-moment`

Lean node declaration, verbatim:

```lean
theorem eq_coordinate_error_second_moment
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (hM : M ∈ physicalPalmSection) (F : DiagonalPoint → ℝ) (k Ctest Cloc : ℝ)
    (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F)
    (hzero : ∫ x, F x = 0) (hk : 0 < k)
    (hCtest : 0 ≤ Ctest) (hCloc : 0 ≤ Cloc)
    (hLip : ∀ x y, |F x - F y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2|)
    (hE : coordinateChangeErrorLocalizationEvent L M F k (Cloc * k)) :
    |coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F k -
        coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F k| ≤
      Ctest / k ^ 3 * ∫ t in Metric.closedBall (0 : DiagonalPoint) (Cloc * k),
        |coordinateChangeCenteredHeight L M t| ^ 2
```

- Source hypotheses at §6.1 [`sec:quantitative-coordinate-change`]: `hE` is the interpolation-preimage localization event, `hcompact` fixes the compact test support, and `hLip` expresses membership in the uniformly bounded C¹ test family.
- Source quantifiers: fixed Palm realization `M`, test `F`, scale `k`, and localization/test-family constants are the theorem binders.
- Source conclusion at eq. (6.7) [`eq:coordinate-error-second-moment`]: the left side is `|I_k(F)-X_k(F∘A)|`; `coordinateChangePhysicalBaseIntegral` and `coordinateChangeReferenceIntegral` are those source integrals, and the right side is the local integral of `g²` with the `k⁻³` factor.
- The source's two coordinate descriptions and the source identity `I_k(F)=...` are discharged by `st_cc_volume`; the chart error estimate is applied only after its physical and diagonal slices are proved integrable.
- `Ctest` is the C¹ family bound and `Cloc` is the localization radius constant; the tex uses a generic `C` for these constants, which may change from line to line.
- The enclosing source context's zero-integral test clause is `hzero`; compact support and smoothness are `hcompact` and `hF`; `hM` encodes the proper fixed boundary lift and horizontal root condition.
-/

end TiltedIsing.Impl.Transfer

end
