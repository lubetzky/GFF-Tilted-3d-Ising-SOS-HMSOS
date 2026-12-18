-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBItem5NamedDegree
public import TiltedIsing.Impl.RG.RouteBProjectedBandReadSelected
public import TiltedIsing.Impl.RG.RouteBStoppedShellLaws
import TiltedIsing.Impl.RG.RouteBProjectedMassBand
import TiltedIsing.Impl.RG.BulkFirstStepRates
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # The stopped projected band read from counted predecessor envelopes -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun Filter
open scoped ENNReal Topology

/-- A shared two-source envelope at each prefix supplies the band read
on the stopped trace at every positive source normalization. -/
theorem packet8RouteBProjectedBandReadOn_of_countedPredecessors
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCorrected : Packet8AtomicCorrectedOn P) (hShell : Packet9SelectedNativeSourceShellByEdgeSetOn P)
    (C : JetFlowConstants) {B M K cPlanar Cp : ℝ}
    (hM : 0 < M) (hPlanar : 0 < cPlanar) (hCp : 0 < Cp)
    (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hFlow : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    (hDisc : P188.Along P.hRun.selection (fun _ T => Packet8SelectedRunningDisc T C))
    {r : ℝ} (hr : r ≤ Real.pi) (hBand : r ≤ P.hRun.selection.s.val / P.hRun.support.val)
    {k b : ℝ} (hk : 0 < k) (hb : 8 * Real.sqrt cPlanar ≤ b)
    (hEnvelope : Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      ∀ j, ∀ W ∈ ({X, X.withoutLocalMass} : Set _), ∃ L : ENNReal, L < ⊤ ∧
        Env (fun u (r : Item5RelativeSourceSlot 1) =>
          let v := r.atAnchor u
          let s := infraredScale T.native.shell j
          r.weight k b s s u * ‖W.toPrimitive.sourcePrepared j v.word v.degree v.legs v.positions‖ₑ) L) :
    Packet8AtomicEventuallyOn P fun A _ =>
      ∀ ell : ℝ, 0 < ell → Packet8RouteBProjectedBandReadAt A.trajectory ell r := by
  obtain ⟨a,c,K₀,σ,hσ,hCorrect⟩ := hCorrected
  obtain ⟨βc,hc⟩ := along_stopped P.hRun hCorrect
  obtain ⟨βf,hf⟩ := along_stopped P.hRun hFlow
  obtain ⟨βd,hd⟩ := along_stopped P.hRun hDisc
  have hGeometry : P188.Along P.hRun.selection (fun _ T =>
      r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8) := by
    apply Eventually.of_forall
    intro β hβ ξ i sites
    let T := P188.run P.hRun.selection β hβ ξ i sites
    exact hBand.trans (routeB_massBand_le_selectedGap P.hRun.selection.P
      P.hRun.support.property i T.parameter)
  obtain ⟨βg, hg⟩ := along_stopped P.hRun hGeometry
  let L := max (Cp / cPlanar) (C.c₁ / cPlanar)
  have hL : 0 < L := (div_pos C.c₁_pos hPlanar).trans_le (le_max_right _ _)
  let u := min (C.cΓ / (4 * C.c₁)) (1 / (4 * L))
  have hu : 0 < u := lt_min (div_pos C.cΓ_pos (by positivity [C.c₁_pos])) (by positivity)
  have hSmall : C.c₁ / C.cΓ * u ≤ 1 / 4 := by
    calc
      _ ≤ C.c₁ / C.cΓ * (C.cΓ / (4 * C.c₁)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
      _ = _ := by field_simp [C.cΓ_pos.ne', C.c₁_pos.ne']
  have hReserve : 2 * L * u < 1 := by
    calc
      _ ≤ 2 * L * (1 / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by
        field_simp [hL.ne']
        norm_num
      _ < _ := by norm_num
  obtain ⟨B₀,q,hq,hScale⟩ := P.nativeScale_decay
  have hCold := (firstBulkRate_tendsto_zero B₀ q hq).eventually_lt_const (div_pos hu hM)
  obtain ⟨βcold,hColdAt⟩ := eventually_atTop.mp (hScale.and hCold)
  filter_upwards [eventually_ge_atTop βc, eventually_ge_atTop βf, eventually_ge_atTop βd,
    eventually_ge_atTop βg, eventually_ge_atTop βcold, packet8_routeB_shellLaws_on_stoppedTrace hShell,
    hEnvelope] with β₀ hβc hβf hβd hβg hβcold hLaws hAt
  intro hbase β hβ hb' x y hx ell hell
  obtain ⟨hT, hCaps⟩ := hf β₀ hβf β hβ hb' x y hx
  obtain ⟨hPoint, hAnalytic⟩ := hLaws hbase β hβ hb' x y hx
  have hβ' : βcold ≤ β := hβcold.trans ((le_max_right ..).trans hβ)
  obtain ⟨hUpper,hLimit⟩ := hColdAt β hβ'
  have hSize : M * P.nativeScale β ⟨(x,y),hx⟩ < u := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp ((hUpper ⟨(x,y),hx⟩).trans_lt hLimit)
  have hMd : 0 ≤ M * P.nativeScale β ⟨(x,y),hx⟩ := by
    obtain ⟨_,_,O,_,_,_,hO,_,_⟩ := hCaps.1
    exact mul_nonneg hM.le (O.dBeta_pos.le.trans hO)
  refine packet8RouteBProjectedBandReadAt_of_causalCaps_and_countedPredecessors _ hT
    (hc β₀ hβc β hβ hb' x y hx) hσ C hPlanar hCp hDegree hMd hSize hSmall hReserve
    hCaps (hd β₀ hβd β hβ hb' x y hx) hAnalytic hPoint hell hr (hg β₀ hβg β hβ hb' x y hx) hk hb
    (hAt hbase β hβ hb' x y hx)

end TiltedIsing.Impl.RG.Weak51
