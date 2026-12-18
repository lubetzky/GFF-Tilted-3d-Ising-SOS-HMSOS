-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalStopping
public import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticBounds
public import TiltedIsing.Impl.Transfer.WitnessLastModeWaveFunction
import Mathlib.Tactic

/-! # Bare quadratic bounds for the actual stopped modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- The bare quadratic coefficients of the actual stopped modes are uniformly
bounded, and are bounded away from zero at a character separating the shifted
grid from both zeros. The small-ratio hypothesis supplies the sublinear growth
of the inverse wave function (the proof of Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_stoppedQuadraticBounds_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily) {H B : ℝ}
    (hH : 0 < H) (hB : 0 < B) :
    ∃ g A : ℝ, 0 < g ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar)
        {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup z →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
        (∀ j < S.J, ‖M.torusHistory.z (j + 1)‖ ≤ 1 / 4) →
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) →
        (∀ ω, rgFourierProjection (M.infrared.shell.p ω + S.q ω) = S.mode ω ∧
          ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω))) →
        ∀ ω, let a := lastModeBareCoefficient M.physical T.scale ω (S.q ω) (M.torusHistory.Z S.J)
          ‖a‖ ≤ A ∧ (Real.pi / (2 * H * T.scale) ≤ ‖S.q ω‖ → g ≤ ‖a‖) := by
  let E := Real.sqrt ((Real.pi / 4) / B) + 1
  obtain ⟨g, A, hg, hA, N₀, hquad⟩ :=
    witnessLastMode_dressedQuadraticBounds_of_waveFunction F H E (1 / 2) hH (by norm_num)
  refine ⟨g, A, hg, hA, N₀, ?_⟩
  intro z β w Dk δ M hP T y S hT hN hlo hratio hnear hq ω
  have hN₁ : (1 : ℝ) ≤ T.scale := by
    exact_mod_cast (Nat.succ_le_iff.mpr T.scale.pos)
  have hz := witnessLastMode_waveFunction_bound_of_ratio M.torusHistory S.J T.scale
    M.infrared.shell.dStar.val B hN₁ hB hlo hratio
  have hz' : ‖(M.torusHistory.Z S.J)⁻¹ - 1‖ ≤ E * (T.scale : ℝ) ^ (1 / 2 : ℝ) := by
    apply hz.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    have hd : M.infrared.shell.dStar.val ≤ Real.pi / 4 := by
      linarith [M.infrared.shell.chart_radius]
    exact add_le_add_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd hB.le)) 1
  have hplus := M.center_eq.1.trans (M.plus_eq.trans
    (congrArg physicalDispersionPlusCenter hP))
  have hminus := M.center_eq.2.trans (M.minus_eq.trans
    (congrArg physicalDispersionMinusCenter hP))
  by_cases hω : ω = 0
  · subst ω
    have h := hquad z T hT hN (rgKasteleynModeShift T y) (S.mode 0) true
      (by simpa only [hplus, ite_true] using hnear 0) (S.q 0)
      (by simpa only [hplus, ite_true] using (hq 0).1) (by simpa only [hplus, ite_true] using (hq 0).2)
      (M.torusHistory.Z S.J) hz'
    have hq₀ := (hq 0).2
    rw [hplus] at hq₀
    simpa only [lastModeBareCoefficient, hP, ite_true, ← hq₀] using h
  · rw [Fin.eq_one_of_ne_zero ω hω]
    have h := hquad z T hT hN (rgKasteleynModeShift T y) (S.mode 1) false
      (by simpa only [hminus, Bool.false_eq_true, ite_false] using hnear 1) (S.q 1)
      (by simpa only [hminus, Bool.false_eq_true, ite_false] using (hq 1).1) (by simpa only [hminus, Bool.false_eq_true, ite_false] using (hq 1).2)
      (M.torusHistory.Z S.J) hz'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hq₁ := (hq 1).2
    rw [hminus] at hq₁
    simpa only [lastModeBareCoefficient, hP, ite_eq_right h10, ← hq₁,
      Bool.false_eq_true, ite_false] using h

/-- The matched-bulk-flow obligation of the zero-source formula at the
actual moving stop. The scale equality is the one furnished by the
stopping construction, while the zeros and bare coefficient inequalities
use the same exact-zero family (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_matchedBulkFlow_at_movingStop_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily) {H B : ℝ}
    (hH : 0 < H) (hB : 0 < B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar)
        {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup z →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
        (∀ j < S.J, ‖M.torusHistory.z (j + 1)‖ ≤ 1 / 4) →
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) →
        (∀ ω, rgFourierProjection (M.infrared.shell.p ω + S.q ω) = S.mode ω ∧
          ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω))) →
        S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J →
        (∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
          k = rgFourierProjection M.bulk.pMinus) ∧
        S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
        ‖lastModeBareCoefficient M.physical T.scale 0 (S.q 0) (M.torusHistory.Z S.J)‖ ≤ A ∧
        ‖lastModeBareCoefficient M.physical T.scale 1 (S.q 1) (M.torusHistory.Z S.J)‖ ≤ A := by
  obtain ⟨_, A, _, hA, N₀, hquad⟩ := lastMode_stoppedQuadraticBounds_of_smallRatios F hH hB
  refine ⟨A, hA, N₀, ?_⟩
  intro z β δ w Dk M hP T y S hshape hN hstop hratio hnear hq hscale
  have h := hquad z M hP S hshape hN hstop hratio hnear hq
  refine ⟨?_, hscale, (h 0).1, (h 1).1⟩
  intro k
  rw [congrFun M.symbol_eq k, M.plus_eq, M.minus_eq, hP]
  exact rgDressedFourierDispersion_zero_iff F z k

end TiltedIsing.Impl.Transfer
