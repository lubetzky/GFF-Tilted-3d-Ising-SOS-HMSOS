-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.RG.RouteBProjectedDifferencePreselection
import TiltedIsing.Impl.RG.StoppedRemergeScaleCap

/-! # The projected H₅ comparison at the calibration prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Dimers Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed

/-- At the preselection line and Gram prices, the two projected
admissions at shell zero give the comparison required by
`packet9RouteBLowShellCalibration_of_commonSourceScale`. The reference
coupling and density coefficients come from the same stopped member. -/
theorem packet9RouteB_calibrationDifferenceOn_of_shortLag
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (C : JetFlowConstants) (Cd : ℝ) :
    let h := packet8_shortLagSelected_of_approvedInputs
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
    let P := h.choose
    let sp := P.hRun.support
    let prices := packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp)
      ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
    ∀ {κ b δ : ℝ}, 0 ≤ κ → κ ≤ prices.2.2.val → 0 ≤ b → 0 ≤ δ →
    Packet8AtomicEventuallyOn P fun A J =>
      let T := A.trajectory
      let R := packet8_stoppedReference_of_packet5On P
      let g := J.inverse T.quarticLimit
      ∀ (S : Packet8NativeSelectedDensityAt A.matched
          (packet7C3ReferenceDensityHistory T.native J.inverse _ R.radius_pos J.field_pos) Cd)
        (band : ℝ) (V : RouteBReferenceOrders) hfin (ell : ℝ),
        let A₀ := movingNativeChart T.outer
        let X := (routeBRestoreInitialOrdinaryQuartic A₀ g
          (routeBOrientedTaylorRun A₀ band g S.c V hfin)).routeBScale ell
        let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
        0 < ell →
        X.Admissible κ b 1 1 1 1 prices.1.val prices.2.1.val 1 δ 0 0 →
        Y.Admissible κ b 1 1 1 1 prices.1.val prices.2.1.val 1 δ 0 0 →
        ∃ Q, Packet8RouteBDifferenceAt X Y prices.1.val prices.2.1.val 1 κ b Q := by
  intro h P sp prices κ b δ hκ hRate hb hδ
  obtain ⟨_, _, hCap, _, hQuartic, _, _, _, _, _, hMark, _, _, _, _, hCaps, _⟩ :=
    h.choose_spec
  have hInner := hCap.trans (packet10StoppedP188RemergeScaleCap_le_innerR0 sp hPrinted)
  have hCurv := hCap.trans (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  obtain ⟨_, _, _, rfl, rfl, rfl, _, _, _, hDifference⟩ :=
    packet8RouteBProjected_differenceOn_at_preselectionPrices_of_admissible P hPrinted
      hQuartic hMark hCaps.toCausalFlowCaps hInner hCurv Cd (packet8RouteBEndpointRate sp)
      ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
  filter_upwards [hDifference] with β₀ hAt
  intro hbase β hβ hbβ x y hx T R g S band V hfin ell A₀ X Y hell hX hY
  exact hAt hbase β hβ hbβ x y hx S band V hfin ell κ b 1 1 1 1
    prices.1.val prices.2.1.val δ hell.le hκ hRate hb hδ zero_le_one zero_le_one
    le_rfl le_rfl hX hY

end TiltedIsing.Impl.RG.Weak51
