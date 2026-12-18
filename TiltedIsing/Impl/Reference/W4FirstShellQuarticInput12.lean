-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellQuarticLinear
public import TiltedIsing.Impl.Reference.QuarticRestartEstimates
public import TiltedIsing.Impl.Reference.C3QuarticIncrementRate
import TiltedIsing.Impl.Reference.GMT17PrintedComparison
import Mathlib.Tactic

/-! # R0 and the shell-one linear quartic bound from the GMT17 input

The half-rate increment export `Packet7C3SelectedR0WithQuarticIncrementRateAtCap` is produced from
the printed trajectory input (`GMT17Proposition10Input`): the printed-localization
comparison of the selected charts is unconditional
(`GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2`), and the ordinary quartic
restart estimates follow from the same input
(`selectedNativeQuarticRestartEstimates_of_proposition10`). -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- **R0 with the quartic increment rate, from the GMT17 input.** -/
theorem packet7C3SelectedR0WithIncrementRate_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ Packet7C3SelectedR0WithQuarticIncrementRateAtCap support S₀ := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sᵤ, hSᵤ, hNative⟩ :=
    selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  exact ⟨S₀, hS₀, packet7C3SelectedR0_quarticIncrementRate_of_printedLocalizationV2_and_restartEstimates
    support hsupport S₀ hS₀ ⟨Sᵤ, hSᵤ, fun W s b P hs => hNative P hs⟩ hV2 hPrinted⟩

/-- **Shell-one quartic, linear and uniform in the chart, from the GMT17 input.** -/
theorem packet7W4_firstQuartic_linear_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        ‖g‖ < r → ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ A * ‖g‖ := by
  obtain ⟨S₀, -, hR0⟩ := packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport
    hPrinted
  exact packet7W4_firstQuartic_linear_of_incrementRate support S₀ hR0

/-- **Clause `Q` of `Packet7W1SelectedPhysicalAtDepth` at depth zero, from the GMT17 input.** For members
with `s.val ≤ S` there are a radius `r` and a constant `Q`, both before the chart, such that the
shell-one quartic clause `‖quartic 1 / sqrtDisc ^ 2‖ ≤ Q * ‖g‖` (the case `j = 0` of the clause
`∀ k ≤ j, …` of the consumer) holds for every chart and every `‖g‖ < r`. -/
theorem packet7W4_firstQuarticClause_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r Q : ℝ, 0 < r ∧ 0 ≤ Q ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
          ∀ k ≤ 0, ‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i) g).localCoefficients
            (k + 1)).quartic / ((packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℂ) ^ 2‖ ≤
              Q * ‖g‖ := by
  obtain ⟨S, hS, H⟩ := packet7W4_firstQuartic_linear_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, fun W s b P hs => ?_⟩
  obtain ⟨r, A, hr, hA, hB⟩ := H W s b P hs
  exact ⟨r, A / s.val ^ 2, hr, div_nonneg hA (sq_nonneg _), fun i g hg =>
    packet7W4_firstQuarticClause_of_linear P i hA (hB i g hg)⟩

end TiltedIsing.Impl.Reference.Packet7R1
