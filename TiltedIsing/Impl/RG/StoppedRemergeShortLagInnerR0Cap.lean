-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.Brouwer.FixedPointInput
public import TiltedIsing.Impl.HoneycombParity.SignFormula

/-! # The inner GMT17 Proposition 10 cap on the ShortLag leaf's selection -/

public section

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected run used by the ShortLag leaf stays below the inner
GMT17 Proposition 10 scale ceiling at the support of that run. -/
theorem packet10_selectedShortLagFamily_scale_le_innerR0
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
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hR0 (F : Family) (hF : Admissible F) :=
      (packet7C3SelectedR0WithIncrementRate_of_proposition10
        (I F hF).hRun.support.val (I F hF).hRun.support.property hPrinted).choose_spec.2
    ∀ F hF, (I F hF).hRun.selection.s.val ≤ (hR0 F hF).choose := by
  intro ε hε hsmall hSelected I hR0 F hF
  exact (hSelected F hF).choose_spec.2.2.1.trans
    (packet10StoppedP188RemergeScaleCap_le_innerR0 (I F hF).hRun.support hPrinted)

/-- The canonical short-lag selection lies below the finite-window flat-beta
ceiling at its selected support. -/
theorem packet10_selectedShortLagFamily_scale_le_flatBetaCap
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
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling (I F hF).hRun.support hPrinted).choose := by
  intro ε hε hsmall hSelected I F hF
  exact (hSelected F hF).choose_spec.2.2.1.trans
    (packet10StoppedP188RemergeScaleCap_le_flatBetaCap (I F hF).hRun.support hPrinted)

/-- The canonical short-lag selection lies below the compact Route B
ceiling at its selected support. -/
theorem packet10_selectedShortLagFamily_scale_le_routeBCompactCap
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
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet8RouteBReferenceCompactScaleCap (I F hF).hRun.support hPrinted).val := by
  intro ε hε hsmall hSelected I F hF
  exact (hSelected F hF).choose_spec.2.2.1.trans
    (packet10StoppedP188RemergeScaleCap_le_routeBCompactCap (I F hF).hRun.support hPrinted)

/-- The canonical short-lag selection lies below the Route B curvature
ceiling at its selected support. -/
theorem packet10_selectedShortLagFamily_scale_le_routeBCurvatureCap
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
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet8RouteBCurvatureScaleCap (I F hF).hRun.support).val := by
  intro ε hε hsmall hSelected I F hF
  exact (hSelected F hF).choose_spec.2.2.1.trans
    (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap (I F hF).hRun.support hPrinted)

/-- The canonical short-lag picks retain the joint running disc and Wick
budget at the same causal prices as their flow caps. -/
theorem packet10_selectedShortLagFamily_causalFlowCapsWithRunningDisc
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
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    ∀ F hF, Packet8SelectedCausalFlowCapsAlongWithRunningDisc (I F hF).hRun.selection := by
  intro ε hε hsmall hSelected I F hF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCaps, _⟩ :=
    (hSelected F hF).choose_spec
  exact hCaps

end TiltedIsing.Impl.RG.Weak51
