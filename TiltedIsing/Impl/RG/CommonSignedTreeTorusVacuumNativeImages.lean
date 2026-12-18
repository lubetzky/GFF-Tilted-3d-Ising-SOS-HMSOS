-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalImages
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPairedGauge
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import Mathlib.Tactic

/-! # Lattice images of the two actual vacuum covariances -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

/-- The lattice row of the absorbed covariance at native cutoff zero or
one. Both moving zero phases are on the original site carrier. -/
@[expose] noncomputable def physicalVacuumNativeLatticeRow
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x : HexCoord) : ℂ :=
  dressedSourceFastSpatialMatrixElement F z x +
    ∑ w : Fin 2, Complex.exp (Complex.I * (momentumPairing (O.shell.p w) (x.1,x.2) : ℂ)) *
      shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w)
        (x.1,x.2)

/-- A signed entry on the original Berezin sites. The same two endpoint
gauges multiply the principal image and all other images. -/
@[expose] noncomputable def physicalVacuumNativeSiteImage
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w b : HexCoord)
    (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  (torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b) *
    (τ⁻¹ γ.val * physicalVacuumNativeLatticeRow S.family S.member O j (R w - R b + γ.val))

private theorem nativeLatticeRow_fourier_of_decay
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O) (j : Fin 2)
    {R : ℝ} (hR : R < Real.pi) :
    let P := sourceFastSetup F z
    let g w := physicalTorusUVLocalCorrection P O j w
    (∀ w, Continuous (g w)) →
    (∀ w q, R < momentumNorm q → g w q = 0) →
    (∀ w, Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation (g w) (x.1,x.2)‖)) →
    let f := physicalVacuumNativeLatticeRow F z O j
    Summable (fun x => ‖f x‖) ∧
      ∀ k : ℝ × ℝ, (∑' x : HexCoord, f x *
        Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))) =
        physicalTorusUVNativeFastSymbol P O j k := by
  intro P g hcont hsupp hs f
  let p (k : ℝ × ℝ) (x : HexCoord) :=
    Complex.exp (Complex.I * (momentumPairing k (x.1,x.2) : ℂ))
  let K w (x : HexCoord) := shellInverseFourierInterpolation (g w) (x.1,x.2)
  let a (x : HexCoord) := dressedSourceFastSpatialMatrixElement F z x
  have hp (k : ℝ × ℝ) (x : HexCoord) : ‖p k x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hpa (w : Fin 2) : Summable (fun x => ‖p (O.shell.p w) x * K w x‖) := by
    simpa only [norm_mul, hp, one_mul] using hs w
  have ha := movingFastSpatialMatrixElement_summable F z
  have hm : Summable (fun x => ‖a x‖ + ∑ w : Fin 2, ‖p (O.shell.p w) x * K w x‖) :=
    ha.add (summable_sum fun w _ => hpa w)
  have hf : Summable (fun x => ‖f x‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
    (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  refine ⟨hf, fun k => ?_⟩
  let b (x : HexCoord) := Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))
  have hb (x : HexCoord) : ‖b x‖ = 1 := by
    dsimp [b]
    rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
  have h1 : Summable (fun x => a x * b x) := by
    apply Summable.of_norm
    simpa only [norm_mul, hb, mul_one] using ha
  have h2 (w : Fin 2) : Summable (fun x => (p (O.shell.p w) x * K w x) * b x) := by
    apply Summable.of_norm
    simpa only [norm_mul, hb, mul_one] using hpa w
  change (∑' x, (a x + ∑ w : Fin 2, p (O.shell.p w) x * K w x) * b x) = _
  simp only [add_mul, Finset.sum_mul]
  rw [h1.tsum_add (summable_sum fun w _ => h2 w), Summable.tsum_finsetSum (fun w _ => h2 w)]
  rw [physicalTorusUVNativeFast_eq_add_localCorrections F z O hO j k]
  rw [show (∑' x, a x * b x) = movingFastCovarianceSymbol P k from
    movingFastSpatialMatrixElement_latticeFourier F z k]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  exact physicalTorusUVLocalCorrection_latticeFourier_of_decay (g w) (hcont w) hR
    (hsupp w) (hs w) (O.shell.p w) k

/-- The covariance on the original torus sites is the signed sum of
its actual native images. The Fourier hypotheses are local bounds
on the absorbed correction, uniformity can be established before
any period lattice or twist enters. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumNativeSiteImage_hasSum_of_localDecay
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    {R₀ : ℝ} (hR₀ : R₀ < Real.pi)
    (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (w b : HexCoord)
    (hw : (w : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i)
    (hb : (b : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k) :
    let g t := physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j t
    (∀ t, Continuous (g t)) →
    (∀ t q, R₀ < momentumNorm q → g t q = 0) →
    (∀ t, Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation (g t) (x.1,x.2)‖)) →
    Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j w b γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j w b)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k) := by
  intro g hcont hzero hdec
  obtain ⟨ha, hf⟩ :=
    nativeLatticeRow_fourier_of_decay S.family S.member O hO j hR₀ hcont hzero hdec
  let Γ := torusFirstStepModePeriodLattice T
  let R := torusFirstStepModeCoordinates
  let x := R w - R b
  let f := physicalVacuumNativeLatticeRow S.family S.member O j
  let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
  let τ := torusFirstStepOrientationCharacter G.twist
  let phase := torusFirstTreesWhiteSiteGauge G.twist w * torusFirstTreesBlackSiteGauge G.twist b
  have hshift : Function.Injective (fun γ : Γ => x + γ.val) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  have hu (γ : Γ) : ‖(torusFirstStepOrientationCharacter G.twist)⁻¹ γ.val‖ = 1 :=
    torusFirstStepOrientationCharacter_norm G.twist (-γ.val)
  have habs : Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j w b γ‖) := by
    simpa only [physicalVacuumNativeSiteImage, norm_mul, hu, one_mul, Function.comp_def, x, phase, f, R]
      using (ha.comp_injective hshift).mul_left ‖phase‖
  refine ⟨habs, habs.of_norm.hasSum_iff.mpr ?_⟩
  have hq : (x : HexCoord ⧸ Γ) = torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T i - rgBerezinCoordinateIndex T k) := by
    have hsub : (x : HexCoord ⧸ Γ) = (R w : HexCoord ⧸ Γ) - (R b : HexCoord ⧸ Γ) :=
      map_sub (QuotientAddGroup.mk' Γ) (R w) (R b)
    rw [hsub, map_sub]
    exact congrArg₂ (· - ·) (congrArg (torusFirstStepModeQuotientEquiv T) hw)
      (congrArg (torusFirstStepModeQuotientEquiv T) hb)
  rw [physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O weight d hd hangle Fchart
    hscale hO hinside cut hcut hsep r hr j i k]
  rw [mul_assoc]
  change (∑' γ : Γ, phase * (τ⁻¹ γ.val * f (x + γ.val))) =
    torusFirstStepModeGauge G.twist * torusFirstStepMovingPeriodicRow T G.twist m
      (torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i - rgBerezinCoordinateIndex T k))
  rw [← hq, torusFirstStep_movingFastRow_eq_gaugedLocal, tsum_mul_left]
  have hsum := torusFirstStep_movingGrid_eq_localImageSum_of_latticeFourier (T := T)
    f ha m (fun k _ => hf k) G.twist x
  change torusFirstStepMovingLocalRow T G.twist m x = ∑' γ : Γ, τ⁻¹ γ.val * f (x + γ.val) at hsum
  rw [← hsum]
  unfold phase
  ring

/-- A native line image is its principal entry at the two lifted slots.
The entire endpoint is translated by its common period, so the gauge
on the line is exactly the product of the two translated endpoint gauges. -/
theorem physicalVacuumNativeSiteImage_eq_zero_at_lifts
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w b : HexCoord)
    (u v : rgPeriodLattice T.basis) :
    physicalVacuumNativeSiteImage S O j w b (torusFirstStep_periodModeEquiv T (u - v)) =
      physicalVacuumNativeSiteImage S O j (w + u.val) (b + v.val) 0 := by
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let f := physicalVacuumNativeLatticeRow S.family S.member O j
  let z := torusFirstStepModeGauge y
  have hdisplacement :
      R w - R b + R (u.val - v.val) = R (w + u.val) - R (b + v.val) := by
    simp only [map_add, map_sub]
    abel
  change ((τ (R w))⁻¹ * (z * τ (R b))) *
      (τ⁻¹ (R (u.val - v.val)) * f (R w - R b + R (u.val - v.val))) =
    ((τ (R (w + u.val)))⁻¹ * (z * τ (R (b + v.val)))) *
      (τ⁻¹ 0 * f (R (w + u.val) - R (b + v.val) + 0))
  rw [hdisplacement]
  simp only [AddChar.map_zero_eq_one, one_mul, add_zero, AddChar.inv_apply',
    map_add, sub_eq_add_neg, map_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_inv_rev,
    inv_inv]
  ring

end TiltedIsing.Impl.RG.Packet3

