-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedRows
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingQuotientMass
import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
import TiltedIsing.Impl.RG.TorusFirstStepModeSplit

/-! # Transformed rows for the moving ultraviolet estimate

The interior black row uses the original Kasteleyn operator with the
moving fast and external multipliers. It retains its small scale factor
on the finite grid (the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The three original weighted neighbours act on the moving quotient
row by multiplication with the shifted Kasteleyn symbol. -/
theorem torusFirstStep_movingPeriodicRow_kasteleynStencil
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (m : ℝ × ℝ → ℂ) (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let shift d := QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset d)) -
      QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset 2))
    (∑ d : Fin 3, (torusFirstStepModeGauge y * (rgBerezinLiquidEdgeWeight w d * y d)) *
      torusFirstStepMovingPeriodicRow T y m (x + shift d)) =
      torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k) x := by
  intro Γ shift
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let I := AddChar (HexCoord ⧸ Γ) ℂ
  let f (η : I) := m (torusFirstStepActualModeMomentum y η)
  let a (d : Fin 3) := torusFirstStepModeGauge y * (rgBerezinLiquidEdgeWeight w d * y d)
  have hD (η : I) : kasteleynSymbol w (torusFirstStepActualModeMomentum y η) =
      ∑ d : Fin 3, a d * η (-shift d) :=
    (rgBerezinModeSymbol_eq_kasteleyn w y hy₀ hy₁ hy₂ η).symm
  change (∑ d : Fin 3, a d * ((N : ℂ)⁻¹ * ∑ η : I, f η * η (-(x + shift d)))) =
    (N : ℂ)⁻¹ * ∑ η : I, (kasteleynSymbol w (torusFirstStepActualModeMomentum y η) * f η) * η (-x)
  simp_rw [hD, mul_left_comm (a _), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro d _
  rw [neg_add, AddChar.map_add_eq_mul]
  ring

/-- The exact interior fast multiplier sampled on the quotient is the
moving cutoff complement, also at original zeros of the symbol. -/
theorem torusFirstStep_movingInteriorFastRow_eq
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    let P := sourceFastSetup F q
    torusFirstStepMovingPeriodicRow T y (fun k => P.mu k * movingFastCovarianceSymbol P k) =
      torusFirstStepMovingPeriodicRow T y (fun k => 1 - (physicalDispersionCutoff P k : ℂ)) := by
  intro P
  have h : (fun k => P.mu k * movingFastCovarianceSymbol P k) =
      fun k => 1 - (physicalDispersionCutoff P k : ℂ) :=
    funext (movingFirstIntegration_fastCovariance_fullMultiplierIdentity F q)
  rw [h]

/-- The sampled transformed external row has the same small interior
black-leg cost as its planar Fourier inverse, for every torus and twist. -/
theorem torusFirstStep_movingInteriorExternal_weightedRow_le
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k) :
    firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) C.externalExponent
      (torusFirstStepMovingPeriodicRow T y (fun k => K.covariance.symbol k * K.externalMultiplier q k)) ≤
      C.externalMass * C.scale := by
  let m (k : ℝ × ℝ) := K.covariance.symbol k * K.externalMultiplier q k
  have hFourier (k : ℝ × ℝ) (hk : |k.1| ≤ Real.pi ∧ |k.2| ≤ Real.pi) :
      (∑' z : HexCoord, K.externalInterior q z *
        Complex.exp (-Complex.I * (momentumPairing k (z.1, z.2) : ℂ))) = m k := by
    simpa [m, FirstStepFamilyData.externalKernelOfOrder] using
      K.externalKernelOfOrder_latticeFourier_of_periodicExternal q 1 firstParametersProfile
        hsmall hprofile k hk
  have h := torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
    (K.externalInterior q) m hFourier C.externalExponent_pos.le (K.external_interior_summable q) y
  change firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) C.externalExponent
    (torusFirstStepMovingPeriodicRow T y m) ≤ _ at h
  exact h.trans (K.external_interior_mass q)

end TiltedIsing.Impl.RG
