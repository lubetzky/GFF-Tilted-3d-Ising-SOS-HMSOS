-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorAbsorbed
import all TiltedIsing.Impl.RG.FirstStepFamilyMovingSupport
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
import Mathlib.Tactic

/-! # The physical Fourier band on both selected cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

/-- The chart displacement and the relative Fourier support together use
at most the outer radius. The strict bare-root margin therefore gives
the band for either absorbed slow covariance. -/
theorem vacuumPlanar_selectedExteriorBand
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (w : LiquidHoneycombWeights) (d : ℝ) (hF : F.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d)
    (hband : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (j a : Fin 2) (q : ℝ × ℝ)
    (hq : physicalTorusUVLocalCorrection (sourceFastSetup F z) O j a q ≠ 0) :
    ‖O.shell.p a‖ + ‖q‖ < Real.pi := by
  let C := dressedSourceChartControl F.source
  let P := sourceFastSetup F z
  let pZ := dressedDispersionFamilyChartPoint F.source.chart F.s₀ z.val
  have houter : adaptedInfraredCutoff O 0 q ≠ 0 := by
    intro h
    have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q = 0 := by
      by_contra! hn
      exact zero_ne_one (h.symm.trans (movingNativeChart_outer_plateau O _ _ hn))
    exact hq (by simp [physicalTorusUVLocalCorrection, h, hn])
  have hsmall : dressedSourceFastScale F.source ≤ C.scaleBound := by
    calc
      _ ≤ dressedDispersionSourceSmallScale F.source := (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source := (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source := (dressedSourceContinuityEpsilon_spec F.source).2.1
      _ = C.scaleBound := rfl
  have hqbound : ‖q‖ ≤ C.matrixBound * F.s₀.val := by
    apply (momentumProductNorm_le q).trans
    apply C.plusSupport F.s₀.val F.s₀.property (F.s₀_small.trans hsmall)
      F.bStar F.bStar_pos (F.bStar_small.trans hsmall) z.val z.property q
    rw [physicalTorusUVOuterCutoff_eq_of_physicalChart F z O hO] at houter
    simpa [P, sourceFastSetup, dressedDispersionSourceFamilySetup_cutoff_eq,
      DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter] using houter
  have hcenter :
      ‖O.shell.p a - Complex.equivRealProd (F.source.chart.p a)‖ ≤
        (dressedSourcePointEstimate F.source).pointBound * F.s₀.val := by
    rw [hO.2.1]
    change ‖Complex.equivRealProd (physicalDispersionPoint P a) -
      Complex.equivRealProd (F.source.chart.p a)‖ ≤ _
    have hmove := movingPoint_bound F z
    have hnorm (z : ℂ) : ‖Complex.equivRealProd z‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact max_le (by simpa [Complex.equivRealProd, Real.norm_eq_abs] using Complex.abs_re_le_norm z)
        (by simpa [Complex.equivRealProd, Real.norm_eq_abs] using Complex.abs_im_le_norm z)
    have hp : physicalDispersionPlusPoint P = pZ := rfl
    fin_cases a
    · simpa [physicalDispersionPoint, hp, pZ] using (hnorm (pZ-F.source.chart.p 0)).trans hmove
    · change ‖Complex.equivRealProd (physicalDispersionPoint P 1)-
        Complex.equivRealProd (F.source.chart.p 1)‖ ≤ _
      rw [F.source.chart.minus_eq_neg_plus]
      have he : Complex.equivRealProd (physicalDispersionPoint P 1)-
          Complex.equivRealProd (-F.source.chart.p 0) =
          -Complex.equivRealProd (pZ-F.source.chart.p 0) := by
        ext <;> simp [physicalDispersionPoint,hp,Complex.equivRealProd] <;> ring
      rw [he, norm_neg]
      exact (hnorm (pZ-F.source.chart.p 0)).trans hmove
  let u := Complex.equivRealProd (F.source.chart.p a)
  have hu : ‖u‖ ≤ max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ := by
    dsimp [u]
    rw [hF]
    fin_cases a
    · simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
        Complex.equivRealProd] using (le_max_left ‖liquidRootPlus w‖ ‖liquidRootMinus w‖)
    · simpa [kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
        Complex.equivRealProd] using (le_max_right ‖liquidRootPlus w‖ ‖liquidRootMinus w‖)
  apply lt_of_le_of_lt _ hband
  have hp : ‖O.shell.p a‖ ≤ ‖O.shell.p a-u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (O.shell.p a-u) u
  have hadd := add_le_add hcenter hqbound
  unfold firstStepFamilyMovingSupportConstant at hscale
  dsimp only [C] at hadd
  rw [add_mul] at hscale
  linarith

end TiltedIsing.Impl.RG.Packet3

