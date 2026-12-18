-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRemainder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPairedGauge
import Mathlib.Tactic

/-! # The actual outer fast lines on a common pair of lifted sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- A fast line of the actual outer integral on fixed lifts of its
white row and black column. The two site phases multiply both the
zero image and every other image of the moving bulk fast row. -/
@[expose] noncomputable def physicalTorusOuterFastImage
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (w b : HexCoord) (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b *
    ((τ⁻¹) γ.val * dressedSourceFastSpatialMatrixElement S.family S.member (R w - R b + γ.val))

private theorem physicalTorusOuterFastImage_summable
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (w b : HexCoord) :
    Summable (fun γ => ‖physicalTorusOuterFastImage S w b γ‖) := by
  let R := torusFirstStepModeCoordinates
  let Γ := torusFirstStepModePeriodLattice T
  let idx (γ : Γ) := R w - R b + γ.val
  have hi : Function.Injective idx := fun _ _ h => Subtype.ext (add_left_cancel h)
  have ha := (movingFastSpatialMatrixElement_summable S.family S.member).comp_injective hi
  have hu (γ : Γ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ γ.val‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-γ.val)
  simpa only [physicalTorusOuterFastImage, norm_mul, hu, one_mul, Function.comp_def, idx, R] using
    ha.mul_left (‖torusFirstTreesWhiteSiteGauge y w‖ * ‖torusFirstTreesBlackSiteGauge y b‖)

/-- The actual site covariance in each contracted outer history is
the absolutely convergent signed sum of moving fast images on any
specified lifts of its two original sites. -/
theorem physicalTorusOuterFastImage_hasSum
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (i j : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (w b : HexCoord)
    (hw : (w : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i)
    (hb : (b : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T j) :
    Summable (fun γ => ‖physicalTorusOuterFastImage S w b γ‖) ∧
      HasSum (physicalTorusOuterFastImage S w b)
        (witnessMovingPhysicalSiteCovariance T S.family S.member y i j) := by
  let R := torusFirstStepModeCoordinates
  let Γ := torusFirstStepModePeriodLattice T
  let x := R w - R b
  let m := movingFastCovarianceSymbol (sourceFastSetup S.family S.member)
  let τ := torusFirstStepOrientationCharacter y
  let phase := torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b
  have hs := physicalTorusOuterFastImage_summable S w b
  refine ⟨hs, ?_⟩
  convert hs.of_norm.hasSum using 1
  refine (congrArg (fun M : Matrix _ _ ℂ => M i j)
    (physicalTorusOuterSiteCovariance_eq_movingSiteCovariance T S.family S.member y)).trans ?_
  have hw' := congrArg (torusFirstStepModeQuotientEquiv T) hw
  have hb' := congrArg (torusFirstStepModeQuotientEquiv T) hb
  change (R w : HexCoord ⧸ Γ) = torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) at hw'
  change (R b : HexCoord ⧸ Γ) = torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T j) at hb'
  change torusFirstStepModeGauge y * torusFirstStepMovingPeriodicRow T y m
    (torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) -
      torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T j)) = _
  have hsub : (x : HexCoord ⧸ Γ) = (R w : HexCoord ⧸ Γ) - (R b : HexCoord ⧸ Γ) :=
    map_sub (QuotientAddGroup.mk' Γ) (R w) (R b)
  rw [← hw', ← hb', ← hsub]
  rw [torusFirstStep_movingFastRow_eq_gaugedLocal T y m w b]
  have hImage : torusFirstStepMovingLocalRow T y m x =
      ∑' γ : Γ, (τ⁻¹) γ.val *
        dressedSourceFastSpatialMatrixElement S.family S.member (x + γ.val) :=
    torusFirstStep_movingFast_eq_localImageSum S.family S.member y x
  change torusFirstTreesWhiteSiteGauge y w * torusFirstStepMovingLocalRow T y m x *
    torusFirstTreesBlackSiteGauge y b = _
  rw [hImage]
  change _ = ∑' γ : Γ, phase * ((τ⁻¹) γ.val *
    dressedSourceFastSpatialMatrixElement S.family S.member (x + γ.val))
  rw [tsum_mul_left]
  unfold phase
  ring

/-- A short lift spends the spatial reserve on the changed fast entry
of the actual outer covariance. The phase is shared with the
principal entry, and the estimate precedes any cofactor bound. -/
theorem physicalTorusOuterFastImage_sub_principal_le_of_shortLift
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (i j : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (w b : HexCoord)
    (hw : (w : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i)
    (hb : (b : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T j)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2))
    (hshort : let x := torusFirstStepModeCoordinates w - torusFirstStepModeCoordinates b
      momentumNorm (x.1, x.2) ≤ B) :
    ‖witnessMovingPhysicalSiteCovariance T S.family S.member y i j -
        physicalTorusOuterFastImage S w b 0‖ ≤
      Real.exp (-C.rowExponent * Real.sqrt L) * C.rowMass := by
  let x := torusFirstStepModeCoordinates w - torusFirstStepModeCoordinates b
  let phase := torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b
  let m := movingFastCovarianceSymbol (sourceFastSetup S.family S.member)
  let Γ := torusFirstStepModePeriodLattice T
  have hgauge : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hp : ‖phase‖ = 1 := by
    simp [phase, torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge,
      torusFirstStepOrientationCharacter_norm, hgauge]
  have hfull : witnessMovingPhysicalSiteCovariance T S.family S.member y i j =
      phase * torusFirstStepMovingLocalRow T y m x := by
    rw [← (physicalTorusOuterFastImage_hasSum S i j w b hw hb).2.tsum_eq]
    change (∑' γ : Γ, phase * ((torusFirstStepOrientationCharacter y)⁻¹ γ.val *
      dressedSourceFastSpatialMatrixElement S.family S.member (x + γ.val))) = _
    rw [tsum_mul_left]
    exact congrArg (phase * ·) (torusFirstStep_movingFast_eq_localImageSum S.family S.member y x).symm
  have hprincipal : physicalTorusOuterFastImage S w b 0 = phase * K.covariance.kernel S.member x := by
    unfold physicalTorusOuterFastImage
    rw [hK]
    simp [phase, x]
  rw [hfull, hprincipal, ← mul_sub, norm_mul, hp, one_mul]
  exact torusFirstStep_movingFast_sub_planar_le_of_kernel_eq S.family K S.member hK
    hB hL hperiod y x hshort

end TiltedIsing.Impl.RG.Packet3

