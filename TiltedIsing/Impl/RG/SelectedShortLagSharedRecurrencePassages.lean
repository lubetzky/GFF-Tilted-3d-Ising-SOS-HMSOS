-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedShortLagStagedCapAndCutLimits
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # The remaining physical passages on the canonical ShortLag member -/

public section

open Filter
open scoped Topology

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The stopped level orders and the three physical passage clauses
supply the shared recurrence on their common disc. -/
theorem p267SharedRecurrence_of_stoppedOrders_and_passages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d cap : ℝ) (hd : 0 < d) (hCap : 0 < cap)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hStop : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ j < jointStop w, P267Step w g j)
    (hCutoff : P267RatioCutoffPassage P d Z)
    (hPeriod : P267RatioPeriodPassage P d Z)
    (hOccurrence : P267SelectedOccurrencePassage P d cap Z) :
    P267SharedRecurrence P := by
  refine ⟨d,hd,cap,hCap,?_⟩
  intro i g hg D
  refine ⟨Z i g,hOccurrence i g hg,hPeriod i g hg,?_,hStop i g hg⟩
  intro H
  have hCut : ∀ᶠ L : ℝ in atTop, ∀ j ∈ Finset.range (H+1), ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z i g j L)) :=
    (eventually_all_finset _).2 fun j _ => hCutoff i g hg j
  filter_upwards [hCut,hStop i g hg,packet8_fixedShell_eventually_lt_jointStop D H] with L hL hStep hDepth
  intro hpos
  exact ⟨fun j hj => hL j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hpos,
    (hStep hpos).mono fun N hN j hj => hN j (hj.trans (hDepth hpos N))⟩

/-- On the canonical ShortLag member the staged construction supplies the
stopped orders. The cutoff, period and signed occurrence passages may use
any common smaller disc. -/
theorem packet8_selectedShortLagFamily_p267SharedRecurrence_of_passages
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
      let P := sel.P
      ∃ d₀ > (0 : ℝ), ∀ (d cap : ℝ), 0 < d → d ≤ d₀ → 0 < cap →
        ∀ (Z : (_ × DressedSourceParameter sel.s.val sel.b) → ℝ → ℕ → ℝ → ℂ),
          P267RatioCutoffPassage P d Z → P267RatioPeriodPassage P d Z →
          P267SelectedOccurrencePassage P d cap Z → P267SharedRecurrence P := by
  intro ε hε hsmall hSelected F hF D₀ sel P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    (hSelected F hF).choose.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨d₀,hd₀,hStop⟩ := selectedStagedStoppedLevelOrders_of_flatBeta P D₀ C r hC hr hFlat
  refine ⟨d₀,hd₀,?_⟩
  intro d cap hd hDisc hCap Z hCut hPeriod hOccurrence
  exact p267SharedRecurrence_of_stoppedOrders_and_passages P d cap hd hCap Z
    (fun i g hg => hStop i g (hg.trans_le hDisc)) hCut hPeriod hOccurrence

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
