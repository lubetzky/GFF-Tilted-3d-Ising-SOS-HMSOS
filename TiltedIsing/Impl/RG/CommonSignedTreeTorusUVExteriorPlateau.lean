-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.FirstStepFamilyMovingSupport
import TiltedIsing.Impl.RG.FirstParametersCutoff
import Mathlib.Tactic

/-! # The selected exterior plateau on the actual moving grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

private theorem liftedCoordinate_eq_of_interior {k t : ℝ} (m : ℤ)
    (hk : |k| ≤ Real.pi) (ht : |t| < Real.pi)
    (hm : k = t + 2 * Real.pi * m) : k = t := by
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
  obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
  have hm₀ : m = 0 := by
    by_contra hn
    rcases (show m ≤ -1 ∨ 1 ≤ m by omega) with h | h
    · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
  simp [hm, hm₀]

/-- The common first-step exterior cutoff is one on the full moving
outer support in the physical Brillouin square. The regular UV and
shell corrections therefore lie in this static retained grid. -/
theorem physicalTorusUVStaticCutoff_eq_one_of_movingSupport
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (F : DressedDispersionSourceFastFamily)
    (hF : F.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare)
    (hne : physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0) :
    (firstParametersCutoff w d hd hangle).chi k = 1 := by
  obtain ⟨t, m, n, hshift, hr⟩ := firstStepFamilyMoving_support_lift F z k hne
  have hp : Complex.equivRealProd (F.source.chart.p 0) = liquidRootPlus w := by
    simp [hF, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  have hm : Complex.equivRealProd (F.source.chart.p 1) = liquidRootMinus w := by
    simp [hF, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  rw [hp, hm] at hr
  have hb : ‖t - liquidRootPlus w‖ ≤ d ∨ ‖t - liquidRootMinus w‖ ≤ d :=
    hr.imp (·.trans hscale) (·.trans hscale)
  have ht : ‖t‖ < Real.pi := by
    have h (p : ℝ × ℝ) (hp : ‖p‖ ≤ max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖)
        (hb : ‖t-p‖ ≤ d) : ‖t‖ < Real.pi := calc
      ‖t‖ = ‖t-p+p‖ := by rw [sub_add_cancel]
      _ ≤ ‖t-p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hb hp
      _ < _ := hinside
    rcases hb with hh | hh
    · exact h _ (le_max_left _ _) hh
    · exact h _ (le_max_right _ _) hh
  have hfst : |k.1| ≤ Real.pi := abs_le.mpr hk.1
  have hsnd : |k.2| ≤ Real.pi := abs_le.mpr hk.2
  have hkt : k = t := by
    exact Prod.ext
      (liftedCoordinate_eq_of_interior m hfst
        ((Real.norm_eq_abs _ ▸ norm_fst_le t).trans_lt ht) (congrArg Prod.fst hshift))
      (liftedCoordinate_eq_of_interior n hsnd
        ((Real.norm_eq_abs _ ▸ norm_snd_le t).trans_lt ht) (congrArg Prod.snd hshift))
  let C := firstParametersCutoff w d hd hangle
  have h₁ (p : ℝ × ℝ) (h : ‖k - p‖ ≤ d) : firstParametersBump d p k = 1 := by
    apply infraredExternalCutoffProfile_one
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)).trans_eq (inv_mul_cancel₀ hd.ne')
  apply le_antisymm (C.chi_range k).2
  change 1 ≤ firstParametersBump d (liquidRootPlus w) k + firstParametersBump d (liquidRootMinus w) k
  rw [← hkt] at hb
  rcases hb with h | h
  · rw [h₁ _ h]
    exact le_add_of_nonneg_right (firstParametersBump_nonneg _ _ _)
  · rw [h₁ _ h]
    exact le_add_of_nonneg_left (firstParametersBump_nonneg _ _ _)

/-- On the selected common exterior cutoff, the effective site
covariance is the signed sum of the original fast covariance and the
absorbed correction, in the original quotient character. -/
theorem physicalTorusUVEffectiveSiteCovariance_eq_fourier_of_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (b white : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let x := torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T b - rgBerezinCoordinateIndex T white)
    let g i := physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i
    physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j b white =
      witnessMovingPhysicalSiteCovariance T S.family S.member G.twist b white +
        torusFirstStepModeGauge G.twist * n⁻¹ * ∑ i, g i * (G.grid i).2 x := by
  intro n x g
  refine physicalTorusUVEffectiveSiteCovariance_eq_fourier_of_plateau G S O cut r hr
    (by rw [hcut]; exact hsep) j ?_ b white
  intro i hi
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
  let χ := adaptedInfraredCutoff O 0 q
  have hχne : χ ≠ 0 := by
    intro hχ₀
    have hν₀ : nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q = 0 := by
      by_contra hν
      exact zero_ne_one (hχ₀.symm.trans (movingNativeChart_outer_plateau O _ q hν))
    apply hi
    change ((χ - _ : ℝ) : ℂ) / localDispersion _ _ q = 0
    rw [hχ₀, hν₀, sub_self, Complex.ofReal_zero, zero_div]
  have houter := physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hO.2.1
    (physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO) i hχne
  unfold torusFirstStepActualModeCutoff
  rw [hcut, physicalTorusUVStaticCutoff_eq_one_of_movingSupport w d hd hangle hinside
    S.family Fchart hscale S.member _ (torusFirstStepActualModeMomentum_mem _ _)
    (houter.trans_ne hχne)]
  exact one_pos

end TiltedIsing.Impl.RG.Packet3

