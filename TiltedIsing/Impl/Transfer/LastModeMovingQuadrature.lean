-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingVacuum
import TiltedIsing.Impl.Transfer.LastModeFourierPhase

/-! # Logarithmic normalization of the actual discarded moment -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

private theorem lastMode_exp_neg_deletedSmoothLogs
    (H : FiniteTorusPrescribedHistory) (J : ℕ) :
    Complex.exp (-(2 * ∑ j ∈ Finset.range J, Complex.log (1 + H.z (j + 1)))) =
      ∏ j ∈ Finset.range J, ((1 + H.z (j + 1)) ^ 2)⁻¹ := by
  rw [Complex.exp_neg, Finset.mul_sum, Complex.exp_sum, Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hz : 1 + H.z (j + 1) ≠ 0 := by
    intro h
    exact H.Z_ne_zero (j + 1) (by rw [H.z_recursion, h, mul_zero])
  rw [two_mul, Complex.exp_add, Complex.exp_log hz, pow_two]

/-- A logarithmic remainder estimate on the actual discarded moment supplies
the scalar equality and bound of `LastModeSourceFormulaSteps.quadratureNormalization`.
The logarithm is supplied as a sum of lifted vacuum and Gaussian terms via
its exponential identity. The two smooth deletions telescope through the
matched normalization, and the Fourier Jacobian supplies the unit phase
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingQuadratureNormalization_of_discardedLog
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} {S : LastModeMovingCoordinates T y}
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hp : ∀ ω, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ω)).val = 1)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J)
    (hzero : ∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
      k = rgFourierProjection M.bulk.pMinus)
    (hplus : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection M.bulk.pPlus) (S.mode 0))
    (hminus : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection M.bulk.pMinus) (S.mode 1))
    (Δ W : ℂ) (C : ℝ)
    (hW : S.discardedMoment D β ξ hT w F 0 = Complex.exp W)
    (herror : ‖W - (rgTorusVolume T : ℂ) * Δ +
      2 * ∑ j ∈ Finset.range S.J, Complex.log (1 + M.torusHistory.z (j + 1))‖ ≤ C * δ) :
    ∃ phase r : ℂ, ‖phase‖ = 1 ∧ ‖r‖ ≤ C * δ ∧
      grassmannScalarPart 2 (S.polynomial D β ξ hT w F 0) =
        phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
          ((∏ j ∈ Finset.range S.J, ((1 + M.torusHistory.z (j + 1)) ^ 2)⁻¹) *
            (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2) *
          deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            Dk (S.mode 0) (S.mode 1) * Complex.exp r := by
  let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹
  let a := (rgTorusVolume T : ℂ) * Δ
  let b := 2 * ∑ j ∈ Finset.range S.J, Complex.log (1 + M.torusHistory.z (j + 1))
  let r := W - a + b
  have hphase : ‖phase‖ = 1 := by
    simp only [phase, norm_inv, lastMode_fourierJacobian_norm, inv_one]
  have hexp : Complex.exp W = Complex.exp a * Complex.exp (-b) * Complex.exp r := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [r]
    ring
  refine ⟨phase, r, hphase, herror, ?_⟩
  rw [lastMode_movingScalar_eq_matchedDiscardedMoment_of_plateau F hP hp hscale hzero hplus hminus,
    hW, hexp, show Complex.exp (-b) =
      ∏ j ∈ Finset.range S.J, ((1 + M.torusHistory.z (j + 1)) ^ 2)⁻¹ from
      lastMode_exp_neg_deletedSmoothLogs M.torusHistory S.J]
  dsimp only [phase, a]
  ring

end TiltedIsing.Impl.Transfer
