-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBCountedProjectedNativeRows
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.RouteBProjectedNativeRowsOn

public import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap
public import TiltedIsing.Impl.RG.RouteBItem5NamedDegreeMass
public import TiltedIsing.Impl.RG.RouteBOrdinaryEndpointPreselectionRate
public import TiltedIsing.Impl.RG.RouteBReferenceAdmissibilityAssembly
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryFixedExponent
public import TiltedIsing.Impl.RG.RouteBReferencePreselectionShellControl
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
public import TiltedIsing.Impl.RG.RouteBSelectedScaleBound

public section

open Filter Set

open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

/-- Trace selection variant of the declaration at `RouteBCountedProjectedNativeRows.lean`. -/
theorem packet8RouteBProjected_nativeRowsOn_selectedShortLag_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let selected := traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let P := selected.choose
    ∃ C : JetFlowConstants,
      let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
      let ip : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
      let gp : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
      let prices := packet8RouteBItem5PricesAt P.hRun.support
        (packet8RouteBEndpointRate P.hRun.support) q ip gp
      let degree := packet8RouteBItem5FloorAt P.hRun.support
        (packet8RouteBEndpointRate P.hRun.support) q ip gp
      ∀ κ δ L : ℝ, 0 ≤ κ → κ ≤ prices.2.2.val → 0 < δ →
        Packet8AtomicEventuallyOn P fun A J =>
          Packet8NativeSelectedDensityAt A.matched
            (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
              (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) L →
          ∃ cap > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ cap →
            Packet8RouteBProjectedNativeRowsAt A.trajectory ell prices.1.val prices.2.1.val
              1 1 1 1 κ degree δ := by
  intro ε hε hsmall selected P
  obtain ⟨_, _, _, _, _, _, _, hShell, _, _, _, _, _, _, _, _, _, _, _, _,
    C, hDegree, hEnvelope, _, _, ⟨B, M, K, G, Cp, hB, hM, hK, hG, hCp, hGram, hCaps⟩, _, _⟩ :=
    selected.choose_spec
  refine ⟨C, ?_⟩
  intro q ip gp prices degree κ δ L hκ hκprice hδ
  have hκC : κ ≤ C.κ / 96 := by
    apply hκprice.trans
    dsimp [prices, packet8RouteBItem5PricesAt, q]
    exact min_le_left _ _
  have hb : 0 < degree := by
    dsimp [degree, packet8RouteBItem5FloorAt]
    exact lt_of_lt_of_le zero_lt_one (packet8RouteBItem5Degree_ge_one _ _ _ _ _ _ _ _)
  have h₁ : 2 * C.c₁ ≤ prices.1.val := by
    dsimp [prices, packet8RouteBItem5PricesAt, ip]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hΓ : 2 * C.cΓ ≤ prices.2.1.val := by
    dsimp [prices, packet8RouteBItem5PricesAt, gp]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  exact packet8RouteBProjected_nativeRowsOn_of_densityEnvelope_and_causalCaps
    P C hB hM hK hG hCp hGram hCaps hEnvelope hShell hκ hκC hb hDegree
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one hδ h₁ hΓ L

end TiltedIsing.Impl.RG.Weak51
