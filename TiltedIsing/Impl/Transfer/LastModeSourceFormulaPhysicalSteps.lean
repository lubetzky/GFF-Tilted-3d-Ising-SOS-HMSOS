-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
import TiltedIsing.Impl.Transfer.WitnessLastModeNormalizationCancellation
import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # The zero-source proof steps at the physical stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the zero-source steps on the original torus from the actual
polynomial's connected action and scalar readouts. These are separate
readouts of one polynomial, before its Berezin integral
(Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sourceFormulaSteps_of_physicalReadouts
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge) {C lo hi : ℝ}
    (hLower : C⁻¹ ≤ 2 * lo) (hUpper : 2 * hi ≤ C)
    (hStopLow : lo ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1))
    (hStopHigh : (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) ≤ hi)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hCut : ∀ ν, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ν)).val = 1)
    (hNear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν))
    (hDist : S.mode 0 ≠ S.mode 1)
    (hGeo : ∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν ∧
      ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.infrared.shell.p ν)))
    (hPlateau : ∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1)
    (hZeros : ∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
      k = rgFourierProjection M.bulk.pMinus)
    (hScale : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J)
    (Δ : ℂ) :
    let X := S.polynomial D β ξ hT w F 0
    let P := grassmannScalarPart 2 X
    let bare ν := lastModeBareCoefficient M.physical T.scale ν (S.q ν) (M.torusHistory.Z S.J)
    (∀ ν, ‖bare ν‖ ≤ C) →
    (∃ uPlus uMinus v : ℂ, ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ C * δ ∧
      X = P • NormedSpace.exp ((bare 0 + uPlus) • pair 0 0 + (bare 1 + uMinus) • pair 1 1 +
        v • (pair 0 0 * pair 1 1))) →
    (∃ phase r : ℂ, ‖phase‖ = 1 ∧ ‖r‖ ≤ C * δ ∧
      P = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
        ((T.scale : ℂ) ^ 2)⁻¹ *
        deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          Dk (S.mode 0) (S.mode 1) * Complex.exp r) →
    LastModeSourceFormulaSteps D β ξ T hT w y M S C Δ F := by
  intro X P bare hBare hAction hScalar
  have hs : (T.scale : ℝ) * infraredScale M.infrared.shell S.J =
      2 * ((T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1)) := by
    rw [infraredScale_succ]
    ring
  have hNearPlus := hNear 0
  have hNearMinus := hNear 1
  have hGeoPlus := hGeo 0
  have hGeoMinus := hGeo 1
  rw [M.center_eq.1] at hNearPlus hGeoPlus
  rw [M.center_eq.2] at hNearMinus hGeoMinus
  refine ⟨?_, fun j _ => lastMode_finiteSourceShellDifference_atZero D β ξ hT w M S F j,
    sub_self _, ?_, ⟨hP, hχ, hCut⟩, ⟨hZeros, hScale, hBare 0, hBare 1⟩, ?_⟩
  · have hLow : C⁻¹ ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J := by
      rw [hs]
      exact hLower.trans (mul_le_mul_of_nonneg_left hStopLow (by norm_num))
    have hHigh : (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ C := by
      rw [hs]
      exact (mul_le_mul_of_nonneg_left hStopHigh (by norm_num)).trans hUpper
    refine ⟨hLow, hHigh,
      hNearPlus, hNearMinus, hDist, hGeoPlus.1, hGeoMinus.1, hGeoPlus.2, hGeoMinus.2,
      fun j hj => hPlateau j (hj.trans (Nat.le_succ _)), ?_⟩
    obtain ⟨u₀, u₁, v, hsmall, hX⟩ := hAction
    let b₀ := bare 0 + u₀
    let b₁ := bare 1 + u₁
    let b₂ := b₀ * b₁ + v
    have hv : b₂ - b₀ * b₁ = v := add_sub_cancel_left _ _
    refine ⟨b₀, b₁, b₂, ?_, ?_⟩
    · rw [← hv] at hX
      rw [lastMode_exp_eq_of_coefficients] at hX
      exact hX
    · change ‖b₀ - bare 0‖ + ‖b₁ - bare 1‖ + ‖b₂ - b₀ * b₁‖ ≤ C * δ
      simpa only [hv, b₀, b₁, add_sub_cancel_left] using hsmall
  · simp only [lastModeBulkSourceShellAtZero, sourceRGSourceOnlyIncrement_zero, tsum_zero]
  · obtain ⟨phase, r, hphase, hr, he⟩ := hScalar
    refine ⟨phase, r, hphase, hr, ?_⟩
    rw [witnessLastMode_normalizationCancellation]
    exact he

end TiltedIsing.Impl.Transfer
