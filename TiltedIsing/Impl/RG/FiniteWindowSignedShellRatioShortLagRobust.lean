-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedLimits
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioStrictMargin
public import TiltedIsing.Impl.RG.FiniteWindowStagedShortLagCap
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.RG.UVPhysicalCompactBall
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

/-! # The transported shell limits on the canonical ShortLag member, robust to the selection arity

(1) The strict native margin
reads the carry cap `s ≤ (selectedNativeAllDepthComparison_of_proposition10 …).choose` from the
selection by `first | exact h | exact h.1`, where `h` is the 19-fold projection; it therefore
compiles against the 20-conjunct `packet8_shortLagSelected_of_approvedInputs` (last conjunct the
carry cap) and against the 21-conjunct version (the carry cap is the left factor of the last
conjunct). (2) The staged step guards are reduced to the carry guard alone; the seed guard is
proved (`packet9StagedSeedGuard`, `FiniteWindowStagedSelectedGuards.lean`). The two ratio passages remain the
hypothesis `hRatio`; the follow-up module supplies it from the 
`packet8_selectedShortLagFamily_ratioPassages`. -/

public section

open Filter
open scoped ENNReal NNReal SchwartzMap Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun.PlaneContract Packet7R1

/-- One radius `σ`, chosen before the chart,
serves all selected charts of the member and all numbers of marked sources: the chart widths lie in
the compact interval `[s / (4 (1 + b s)), 1/2]` and the discriminants are at least `s²`
(`packet9UV_physicalRescaledBall_on_compact`, `packet9UV_compactSmoothedPairBound`). -/
theorem packet9UVPhysicalBall_on_vacuumPacket
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ σ : ℝ≥0, 0 < σ ∧ ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ := by
  classical
  have h1000 : 0 < Real.sqrt 1000 := Real.sqrt_pos.2 (by norm_num)
  let ε : ℝ := 1 / (64 * Real.sqrt 1000)
  have hε : 0 < ε := by positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    apply le_of_eq
    dsimp only [ε]
    field_simp
  let lo : ℝ := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hd₀ : 0 < s.val ^ 2 := pow_pos s.property 2
  have hPos : Set.Icc lo (1 / 2 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ h => hlo.trans_le h.1
  have hSmooth := packet9UV_compactSmoothedPairBound (Set.Icc lo (1 / 2 : ℝ)) isCompact_Icc hPos
    ε hε hsmall
  obtain ⟨R, hR, hBall⟩ := packet9UV_physicalRescaledBall_on_compact hlo hd₀ ε hε hsmall hSmooth
  refine ⟨R, hR, fun i L hL hS n w p => ?_⟩
  exact hBall (packet7C3SelectedChart P i) (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i) hL hS w p

/-- The canonical ShortLag member has the strict `1/201` native margin at every depth on one real
coupling disc (the GMT17 input and the carry cap of the selection); the carry cap is read by a projection
that does not depend on whether the selection has a conjunct after it. -/
theorem packet8_selectedShortLagFamily_nativeRatio_strict_robust
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), ∀ i (g : ℝ), |g| < d →
      ∀ j : ℕ, ‖nativeStepRatio (packet7C3SelectedChart sel.P i) (g : ℂ) j‖ < 1 / 201 := by
  intro ε hε hsmall hSelected F hF sel
  have hSpec := (hSelected F hF).choose_spec
  have h19 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCap : sel.s.val ≤ (selectedNativeAllDepthComparison_of_proposition10
      (hSelected F hF).choose.hRun.support.val (hSelected F hF).choose.hRun.support.property
      hPrinted).choose := by
    first
    | exact h19
    | exact h19.1
  obtain ⟨d, hd, h⟩ := selectedNativeRatio_strict_prefix_of_comparisonCap
    (hSelected F hF).choose.hRun.support.val (hSelected F hF).choose.hRun.support.property
    hPrinted sel.P hCap
  exact ⟨d, hd, fun i g hg j => h i g hg j ⟨j, Nat.lt_succ_self j⟩⟩

/-- **The transported finite-window shell limits on the canonical ShortLag member, from both ratio
passages, the carry guard and the transported plane limits** (PROVEN UNDER FURTHER ASSUMPTIONS: the
inputs `hBulk`, `hL`, `hksw`, `hPrinted`, the hypotheses `hRatio` and `hCarry`, and the
plane limits). Compared with `packet9StagedTransportedShellLimits_on_shortLag` the step-guard
hypothesis is weakened to the carry guard alone (the seed guard is proved). -/
theorem packet9StagedTransportedShellLimits_on_shortLag_of_carryGuard
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
    let sel := (hSelected F hF).choose.hRun.selection
    (∃ d > (0 : ℝ), ∃ Z,
      P267RatioCutoffPassage sel.P d Z ∧ P267RatioPeriodPassage sel.P d Z) →
    (∃ d > (0 : ℝ), Packet9StagedCarryGuard sel.P d) →
    ∃ d > (0 : ℝ), ∀ i (u : ℝ), |u| < d →
      ∀ c : Fin 3 → Bool → ℂ,
        (∀ m : ℕ, 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₁ : ℕ+,
          ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
            ∀ k : ℕ+, k₁ ≤ k →
              Packet9PlaneShellLimits (packet7C3SelectedChart sel.P i) u
                (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
        Packet9StagedTransportedShellLimits (packet7C3SelectedChart sel.P i) u c := by
  intro ε hε hsmall hSelected F hF D₀ sel hRatio hCarry
  obtain ⟨σ, hσ, hBall⟩ := packet9UVPhysicalBall_on_vacuumPacket sel.P
  obtain ⟨d₁, hd₁, hcarry⟩ := hCarry
  exact packet9StagedTransportedShellLimits_of_cutoffSeed_allPrefixes sel.P hσ
    (by
      obtain ⟨d, hd, h⟩ := packet8_selectedShortLagFamily_nativeRatio_strict_robust hBulk hL hksw
        hPrinted F hF
      exact ⟨d, hd, fun i g hg j l => h i g hg l⟩) hBall hRatio
    (packet9StagedSelectedGuards_of_carry sel.P hd₁ hcarry) (fun H hH =>
      packet9StagedOrdinaryCap_on_shortLag hBulk hL hksw hPrinted F hF D₀ H hH)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
