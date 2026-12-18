-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.SelectedShortLagStagedCapAndCutLimits
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedProducedCap

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedProducedCutLimits

import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits

import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling

import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapSpatial

public section

open Filter

open scoped ENNReal

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

open FiniteWindow FiniteWindow.TwoRun.PlaneContract

/-- Trace selection variant of the declaration at `SelectedShortLagStagedCapAndCutLimits.lean`. -/
theorem packet8_selectedShortLagFamily_stagedOrdinaryCap_and_signedCuts_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData) (H : ℝ), 0 ≤ H →
    let sel := (I F hF).hRun.selection
    let P := sel.P
    (∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 ≤ C ∧
      ∀ κwork ≤ κ, ∀ (i : _ × DressedSourceParameter sel.s.val sel.b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ {m : ℕ} (G : Fourier m) (j : ℕ), j < jointStop w →
          stagedOrdinaryNuExt w H κwork j (packet9PreparedShellCoordinates w g G j 0) ≤
            ENNReal.ofReal (C*|g|)) ∧
    ∃ d > (0 : ℝ), ∃ V, P267StoppedSignedCutLimits P d V := by
  intro ε hε hsmall hSelected I F hF D₀ H hH sel P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap_forTrace hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    (I F hF).hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨κ,d,A,hκ,hd,hA,hCap⟩ := selectedStagedOrdinaryCap_of_flatBeta P D₀ ε hε hsmall H hH C r hC hr hFlat
  refine ⟨⟨κ,d,A,hκ,hd,hA,?_⟩,selectedP267StoppedSignedCutLimits_of_flatBeta P D₀ C r hC hr hFlat⟩
  intro κwork hκwork i g hg
  filter_upwards [hCap i g hg] with L hL
  intro hpos
  filter_upwards [hL hpos] with M hM
  intro w m G j hj
  exact (stagedOrdinaryNuExt_mono_spatial w H hκwork j _).trans (hM G j hj)

end TiltedIsing.Impl.RG.Weak51
