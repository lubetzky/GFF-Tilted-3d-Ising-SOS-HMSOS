-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUnaryScalarMass
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import TiltedIsing.Impl.Reference.ReceivingSeries
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- The zero-ordinary-order scalar estimate holds for the represented
insertion itself. The native scalar contraction sees only the receiving
projection, and the linear readout preserves the coordinate sums. -/
theorem wardUnaryScalar_zeroOrder_mass_le_of_rootedRepresentation
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (hT : 0 < (packet7InitialRadius D/2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : Field D L) (a : ℝ≥0∞) (hx : RootedWardRepresented D L hT κ ρ j x a) :
    let ζ := (nativeDivisor D g j)⁻¹
    let δ := (16*(384/Real.pi^2))*‖ζ‖/ρ^2
    δ ≤ 1 →
    ∀ X : Field D L,
      ‖scalarPart (PowerSeries.coeff 0 (markedStepLogSeries
        (partialWick (nativeReceivingCovariance D g L j)) X
        (substitute (rescaleEven ζ x))))‖ₑ ≤ ENNReal.ofReal δ * a := by
  intro ζ δ hδ X
  rw [coeff_zero_markedStepLogSeries]
  let c := packet7InitialRadius D
  let T := c/2*L
  let R := ((2 : ℝ)^j)⁻¹
  let Q := nativeReceivingLowModeProjection c L j
  let C := nativeReceivingCovariance D g L j
  let S := rescaleEven (m := irDim c L) ζ
  let F : Field D L →ₗ[ℂ] ℂ :=
    scalarPart.comp ((partialWick C).comp (substitute.toLinearMap.comp S))
  have hF (y : Field D L) : F (Q y) = F y := by
    have hScalar (z : Field D L) : scalarPart (Q z) = scalarPart z := by
      rw [show Q = torus (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) from
        nativeReceivingLowModeProjection_eq c L j]
      exact scalarPart_torus _ _
    have hScale : Q (S y) = S (Q y) := by
      simpa only [Q, S, nativeReceivingLowModeProjection_eq] using
        (torus_rescale (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) ζ y)
    have hSub : Q (substitute (S y)) = substitute (Q (S y)) := by
      simpa only [Q, nativeReceivingLowModeProjection_eq, Function.comp_def] using
        (torus_substitute_of_mode (m := irDim c L) (fun i => if i ∈ lowShellModes c L j then 1 else 0) (S y))
    have hWick : Q (partialWick C (Q (substitute (S y)))) = Q (partialWick C (substitute (S y))) := by
      apply partialWick_lowModeProjection
      exact (packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
        (packet7Radius_pos D) L j (nativeStepRatio D g j)
    change scalarPart (partialWick C (substitute (S (Q y)))) =
      scalarPart (partialWick C (substitute (S y)))
    rw [← hScale, ← hSub, ← hScalar (partialWick C (Q (substitute (S y)))), hWick, hScalar]
  obtain ⟨-, I, U, _, hRead, hMass⟩ := hx
  letI : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) hT⟩
  let v (l : I) := rootedJetWord D L (U l).colors (U l).directions (U l).coefficient
  have hSum := wardLinear_hasSum_of_coords F (Q x) (fun l => Q (v l)) hRead
  simp only [hF] at hSum
  let M (l : I) := rootedJetMass T κ ρ R (U l).directions (U l).coefficient
  have hBound (l : I) : ‖F (v l)‖ₑ ≤ ENNReal.ofReal δ * M l := by
    have h := wardUnaryScalar_zeroOrder_mass_le D g j hL hz κ ρ hκ hρ (U l) hδ X
    change ‖scalarPart (partialWick C (substitute (S (v l))))‖ₑ ≤
      ENNReal.ofReal δ * rootedJetMass T κ ρ R (U l).directions (U l).coefficient
    rw [coeff_zero_markedStepLogSeries] at h
    exact h
  change ‖F x‖ₑ ≤ _
  refine (hSum.enorm_le_of_bounded (ENNReal.summable (f := fun l => ENNReal.ofReal δ * M l)).hasSum
    hBound).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl hMass

end TiltedIsing.Impl.RG.Weak51.WardMerger
