-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import TiltedIsing.Impl.Transfer.LastModeMovingReciprocalGrid
import Mathlib.Tactic

/-! # Planar symbol of the native ultraviolet compensation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Set Transfer Weak51
open scoped ContDiff Topology

noncomputable section

/-- The free UV determinant correction on a single moving flavour. The
difference of the outer and native cutoffs removes a neighbourhood of
the zero and keeps the same compensation as the finite Berezin integral. -/
@[expose] def physicalT3NativeUVJetCorrection
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  ((adaptedInfraredCutoff O 0 q -
      nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q : ℝ) : ℂ) /
    localDispersion O.shell w q *
    (if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q)

/-- The finite UV determinant uses the translated planar correction even
on the common plateaus, where the correction is zero. -/
theorem physicalT3_nativeUVJetFactor_eq_planar_of_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member)) (i : Fin G.modes) :
    let q := finiteVolumeBBFGridMomentum
      (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    physicalTorusUVJetFactor G S O 0 i =
      1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) (G.grid i).1 q := by
  intro q
  let χ := adaptedInfraredCutoff O 0 q
  let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q
  change 1 + ((χ - ν : ℝ) : ℂ) / _ * _ = 1 + ((χ - ν : ℝ) : ℂ) / _ * _
  by_cases he : χ = ν
  · simp [he]
  have hχ₀ : χ ≠ 0 := by
    intro hz
    have hν₀ : ν = 0 := by
      by_contra hν
      exact zero_ne_one (hz.symm.trans (movingNativeChart_outer_plateau O 0 q hν))
    exact he (hz.trans hν₀.symm)
  have ha := S.compensatingJet_eq_activeFlavourJet_of_chart O (congrFun hp)
    (congrFun hχ) (G.grid i) (lt_of_le_of_ne (infraredCutoff_value_bounds _ _).1 hχ₀.symm)
  change _ = (if (G.grid i).1 = 0 then
    physicalDispersionJetPlus (sourceFastSetup S.family S.member) q
    else physicalDispersionJetMinus (sourceFastSetup S.family S.member) q) at ha
  rw [ha]

/-- The UV correction has a uniform small-disc reserve under the same
outer-chart margins as the free determinant. This bound is on the
whole plane and therefore also on every shifted reciprocal grid. -/
theorem physicalT3_nativeUVJetCorrection_le_of_chartBounds
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup)
    (hs : P.s0 = O.shell.dStar)
    (I M : ℝ) (hI : 0 < I) (hM : 0 ≤ M)
    (hInv : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hHess : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ M)
    (hcapD : M * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (hy : physicalChartParameterNorm P.y ≤ O.shell.dStar.val) :
    ∀ w q, ‖physicalT3NativeUVJetCorrection O P w q‖ ≤ 1/2 := by
  intro w q
  let s := O.shell.dStar.val
  let χ := adaptedInfraredCutoff O 0 q
  let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q
  let D := localDispersion O.shell w q
  let a := if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q
  have hs₀ : 0 < s := O.shell.dStar.property
  change ‖((χ - ν : ℝ) : ℂ) / D * a‖ ≤ 1/2
  by_cases he : χ = ν
  · simp [he]
  have hχrange : 0 ≤ χ ∧ χ ≤ 1 := infraredCutoff_value_bounds _ _
  have hνrange : 0 ≤ ν ∧ ν ≤ 1 := nativeCutoff_bounds _ _ _
  obtain ⟨hlo, hhi⟩ := cutoffDifference_window O (0 : Fin 2) (q := q) (by simpa using he)
  have hq : ‖q‖ ≤ 2 * I * s := calc
    ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := O.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ I * (2 * s) := by
      gcongr
      exact (momentumProductNorm_le _).trans hhi
    _ = _ := by ring
  have ht := infrared_quadratic_taylor_bound O.shell.D_gevreyTwo.1 M hM hHess (O.shell.p w) q
  rw [O.shell.zero, sub_zero, (O.shell.hasDifferential _).fderiv] at ht
  change ‖D - linearDispersion O.shell w q‖ ≤ M * ‖q‖ ^ 2 at ht
  have herror : M * ‖q‖ ^ 2 ≤ s / 8 := calc
    _ ≤ M * (2 * I * s)^2 := by gcongr
    _ = (M * (2*I)^2 * s) * s := by ring
    _ ≤ (1/8) * s := mul_le_mul_of_nonneg_right hcapD hs₀.le
    _ = _ := by ring
  have hD : s / 8 ≤ ‖D‖ := by
    have h := norm_sub_le D (D - linearDispersion O.shell w q)
    rw [sub_sub_cancel, adaptedLinearDispersion_norm] at h
    linarith [ht.trans herror]
  obtain ⟨hp, hm⟩ := compensatingJet_norm_le P q s hy
  have hajet : ‖a‖ ≤ (s + 2 * ‖q‖) * s := by
    rw [hs] at hp hm
    dsimp only [a]
    split <;> assumption
  have hJ : ‖a‖ ≤ s / 16 := calc
    _ ≤ (s + 2 * ‖q‖) * s := hajet
    _ ≤ (s + 2 * (2 * I * s)) * s := by gcongr
    _ = ((1 + 4 * I) * s) * s := by ring
    _ ≤ (1/16) * s := mul_le_mul_of_nonneg_right hcapJ hs₀.le
    _ = _ := by ring
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div]
  apply (div_le_iff₀ ((by positivity : 0 < s / 8).trans_le hD)).2
  calc
    _ ≤ 1 * (s / 16) := by
      gcongr
      exact abs_le.mpr ⟨by linarith [hχrange.1, hνrange.2], by linarith [hχrange.2, hνrange.1]⟩
    _ = (1/2) * (s/8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by norm_num)

end

end TiltedIsing.Impl.RG.Packet3
