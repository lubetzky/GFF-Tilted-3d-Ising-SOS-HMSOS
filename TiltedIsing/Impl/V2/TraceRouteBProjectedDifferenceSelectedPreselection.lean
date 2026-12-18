-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBProjectedDifferenceSelectedPreselection
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceStoppedRemergeShortLagInnerR0Cap

public import TiltedIsing.Impl.RG.RouteBProjectedDifferencePreselection

public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

/-- Trace selection variant of the declaration at `RouteBProjectedDifferenceSelectedPreselection.lean`. -/
theorem packet8RouteBProjected_differenceOn_selectedShortLag_at_preselectionPrices_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (C : ℝ) (u q i g : P188.Pos) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected := traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let P := hSelected.choose
    let prices := packet8RouteBItem5PricesAt P.hRun.support u q i g
    ∃ κ₀ c₁₀ cΓ₀ : ℝ, κ₀ = prices.2.2.val ∧ c₁₀ = prices.1.val ∧ cΓ₀ = prices.2.1.val ∧ 0 < κ₀ ∧ 0 < c₁₀ ∧ 0 < cΓ₀ ∧
      Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
        let T := A.trajectory
        let R := packet8_stoppedReference_of_packet5On P
        let g := J.inverse T.quarticLimit
        ∀ (S : Packet8NativeSelectedDensityAt A.matched
            (packet7C3ReferenceDensityHistory T.native J.inverse _ R.radius_pos J.field_pos) C)
          (bWide : ℝ) (V : RouteBReferenceOrders) hfin
          (ell κ b ρ Cend Cz Cs c₁ cΓ δ : ℝ),
          let X := (routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
            (routeBOrientedTaylorRun (movingNativeChart T.outer) bWide g S.c V hfin)).routeBScale ell
          let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
          0 ≤ ell → 0 ≤ κ → κ ≤ κ₀ → 0 ≤ b → 0 ≤ δ → 0 ≤ Cend → 0 ≤ Cs →
          c₁₀ ≤ c₁ → cΓ₀ ≤ cΓ →
          X.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
          Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
          ∃ K, Packet8RouteBDifferenceAt X Y c₁ cΓ ρ κ b K := by
  intro ε hε hsmall hSelected P prices
  obtain ⟨_, _, _, _, hQuartic, _, _, _, _, _, hHistoryMark, _⟩ := hSelected.choose_spec
  have hCaps := packet10_selectedShortLagFamily_causalFlowCapsWithRunningDisc_forTrace hBulk hL hksw hPrinted F hF
  have hInner := packet10_selectedShortLagFamily_scale_le_innerR0_forTrace hBulk hL hksw hPrinted F hF
  have hCurv := packet10_selectedShortLagFamily_scale_le_routeBCurvatureCap_forTrace hBulk hL hksw hPrinted F hF
  exact packet8RouteBProjected_differenceOn_at_preselectionPrices_of_admissible P hPrinted hQuartic
    hHistoryMark hCaps.toCausalFlowCaps hInner hCurv C u q i g

end TiltedIsing.Impl.RG.Weak51
