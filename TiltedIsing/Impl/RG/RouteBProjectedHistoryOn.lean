-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRestoredHistoryDifference
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
public import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
public import TiltedIsing.Impl.RG.C3OrdinaryHistoryMark
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn

/-! # Signed history prices on the stopped Route B trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

/-- On the selected inner R0 interval the quartic of the inverse-coupling
C.3 run is real at every depth. -/
theorem packet8RouteB_referenceQuarticRealOn_of_innerR0
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hCap : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose) :
    Packet8AtomicEventuallyOn P fun A J =>
      ∀ j, (packet7C3Quartic A.trajectory.native
        (J.inverse A.trajectory.quarticLimit) j).im = 0 := by
  let S := P.hRun.selection
  let hR0 := (packet7C3SelectedR0WithIncrementRate_of_proposition10
    P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2
  obtain ⟨_, _, _, hSelect, _⟩ :=
    hR0.choose_spec.2.2 P.weights S.s S.b S.P hCap
  obtain ⟨r, _, _, hr, _, _, hReal⟩ := hSelect
  filter_upwards [routeBSelected_outer_mem_compact_on_stoppedTrace P,
    routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic hr] with β₀ hChart hSmall
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi⟩ := hChart hbase β hβ hb x y hx
  obtain ⟨_, _, _, _, _, hRealAt, _⟩ := hReal i
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse T.quarticLimit
  have hNative : T.native = packet7C3SelectedChart S.P i := congrArg physicalNativeShellChart hi
  have hg : |g| < r := by simpa only [Real.norm_eq_abs] using hSmall hbase β hβ hb x y hx
  intro j
  change (packet7C3Quartic T.native g j).im = 0
  rw [hNative]
  exact (hRealAt g hg).2.1 j

/-- Signed histories on the same stopped picks have one bound proportional
to the native scale, for every restored endpoint and common source scaling. -/
theorem packet8RouteBProjected_historyDifferenceOn_of_innerR0
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    (hCap : P.hRun.selection.s.val ≤ (packet7C3SelectedR0WithIncrementRate_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose_spec.2.choose) :
    ∃ H > (0 : ℝ), Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      ∀ (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) hfin (ell : ℝ),
        let X := (routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
          (routeBOrientedTaylorRun (movingNativeChart T.outer) b g c V hfin)).routeBScale ell
        let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
        ∀ j, ‖(X.history j).1 - (Y.history j).1‖ +
          ‖(X.history j).2 - (Y.history j).2‖ + ‖X.outgoing j - Y.outgoing j‖ ≤
          H * P.nativeScale β ⟨(x, y), hx⟩ * decay (1/32)^j := by
  obtain ⟨L, hL, hMarkAt⟩ := hMark
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βflow, hFlowAt⟩ := along_stopped P.hRun hAlong
  let H := 3 * B + L + L / decay (1/8)
  have hH : 0 < H := by dsimp [H]; positivity [decay_pos (1/8 : ℝ)]
  refine ⟨H, hH, ?_⟩
  filter_upwards [eventually_ge_atTop βflow, hMarkAt,
    packet8RouteB_referenceQuarticRealOn_of_innerR0 P hPrinted hQuartic hCap,
    routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic
      (packet8_stoppedReference_of_packet5On P).radius_pos] with β₀ hβf hMark hReal hSmall
  intro hbase β hβ hb x y hx T g b c V hfin ell X Y j
  obtain ⟨hT, hFlow⟩ := hFlowAt β₀ hβf β hβ hb x y hx
  let d := P.nativeScale β ⟨(x, y), hx⟩
  have hd : 0 ≤ d := by
    obtain ⟨⟨_, _, O, _, _, _, hO, _, _⟩, _⟩ := hFlow
    exact O.dBeta_pos.le.trans hO
  have hg : |g| < (packet8_stoppedReference_of_packet5On P).ρ := by
    simpa only [Real.norm_eq_abs] using hSmall hbase β hβ hb x y hx
  have hSigned := packet8RouteB_restoredHistoryDifference_of_realMark T hT
    (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx)
    (packet8_stoppedReference_of_packet5On P).radius_pos C hB.le (mul_nonneg hL.le hd)
    hFlow b c V hfin hg (hReal hbase β hβ hb x y hx) (hMark hbase β hβ hb x y hx) j
  exact hSigned.trans_eq (by
    congr 1
    dsimp only [H]
    ring)

end TiltedIsing.Impl.RG.Weak51
