-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.FiniteWindowStagedShortLagCap
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceSelectedShortLagStagedCapAndCutLimits

public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuaOnSelected

public import TiltedIsing.Impl.RG.SelectedShortLagStagedCapAndCutLimits

public section

open Filter

open scoped ENNReal SchwartzMap

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Trace selection variant of the declaration at `FiniteWindowStagedShortLagCap.lean`. -/
theorem packet9StagedOrdinaryCap_on_shortLag_forTrace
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
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData) (H : ℝ), 0 ≤ H →
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧
      ∀ (i : _ × DressedSourceParameter sel.s.val sel.b) (u : ℝ), |u| < d →
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet9StagedOrdinaryCap (packet7C3SelectedChart sel.P i) u J H 0 (C * |u|) := by
  intro ε hε hsmall hSelected F hF D₀ H hH sel
  obtain ⟨⟨κ,d,C,hκ,hd,hC,hCap⟩, _⟩ :=
    packet8_selectedShortLagFamily_stagedOrdinaryCap_and_signedCuts_forTrace hBulk hL hksw hPrinted F hF D₀ H hH
  refine ⟨d,C,hd,hC,?_⟩
  intro i u hu m J
  filter_upwards [hCap 0 hκ.le i u hu] with L hL
  intro hpos
  filter_upwards [hL hpos] with M hM
  dsimp only
  intro j hj
  exact hM (packet9BareProfileFourier J (packet9InitialDensity (packet7C3SelectedChart sel.P i) u)) j hj

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
