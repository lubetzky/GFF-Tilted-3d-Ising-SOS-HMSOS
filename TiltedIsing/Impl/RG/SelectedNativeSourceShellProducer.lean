-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeLatticeTelescope
public import TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet
public import TiltedIsing.Impl.RG.NativeShellBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Tactic
import TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndHistory

/-! # Native source-shell transfer to the selected trace

The first theorem changes the existing common-radius native shell contract into the 
support-indexed-radius form. The second lifts that adapter through the stopped selection when the
common-radius contract is already available there. Neither theorem asserts a producer of that
contract on the selected trace; the exact selected-trace requirement remains
`Packet9SelectedNativeSourceShellByEdgeSetOn`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Weak51 Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped NNReal ENNReal

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}

/-- The positive-radius first-integration bound required by the native running
shell induction follows from the seed clause the estimate
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem positiveRadiusMarkedBulkNorm_of_P188Seed
    (T : Packet8NativeTrajectoryAt hb hx w d) {B : ℝ} {R : ℝ≥0}
    (hR : 0 < R) (hSeed : P188.Seed T B R) :
    ∃ ρ : ℝ≥0, ∃ M : ℝ, 0 < ρ ∧
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤ ENNReal.ofReal M := by
  let ρ : ℝ≥0 := R / 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact div_pos hR (by norm_num)
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    exact half_le_self hR.le
  exact ⟨ρ, d + B * (ρ : ℝ), hρ, hSeed.1 ρ hρR⟩

/-- The common-radius native source-shell contract implies the 
edge-set-radius contract by choosing the common radius for each finite support. -/
theorem sourceShellSummabilityByEdgeSet_of_sourceShellSummability
    (T : Packet8NativeTrajectoryAt hb hx w d) (h : T.SourceShellSummability) :
    T.SourceShellSummabilityByEdgeSet := by
  obtain ⟨C, c, r₀, hC, hc, hr₀, W, Wuv, hWsym, hUsym, hW0, hU0,
    hWb, hWtwo, hUb, hUtwo, hTaylor⟩ := h
  refine ⟨C, c, hC, hc, W, Wuv, hWsym, hUsym, hW0, hU0, hWb, hWtwo, hUb, hUtwo, ?_⟩
  intro E
  refine ⟨r₀, hr₀, ?_⟩
  intro A hA
  exact hTaylor E A hA

end Packet8NativeTrajectoryAt

namespace Weak51

/-- The first conjunct of the seed field on the selected stopped
run. It is the all-radius marked-bulk bound used by the positive-radius
native source-shell argument (Lemma 5.33 [`lem:source-shell-summability`]); the signed-expansion
conjunct and the remaining estimates are not needed for this step. -/
def Packet9SelectedP188SeedFirstClauseOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ R : ℝ≥0, 0 < R ∧
    P188.Along P.hRun.selection
      (fun d T => ∀ ρ : ℝ≥0, ρ ≤ R →
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
          ENNReal.ofReal (d + P.hRun.selection.B.val * ρ))

/-- The all-radius marked bound gives a positive-radius marked-bulk input on
the same selected run. -/
theorem packet9SelectedP188SeedFirstClauseOn_positiveRadiusMarkedBulkNorm
    {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    (hSeed : Packet9SelectedP188SeedFirstClauseOn P) :
    ∃ R : ℝ≥0, 0 < R ∧
      P188.Along P.hRun.selection (fun _ T =>
        ∃ ρ : ℝ≥0, ∃ M : ℝ, 0 < ρ ∧
          firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤
            ENNReal.ofReal M) := by
  obtain ⟨R, hR, hAlong⟩ := hSeed
  let ρ : ℝ≥0 := R / 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact div_pos hR (by norm_num)
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    exact half_le_self hR.le
  refine ⟨R, hR, ?_⟩
  unfold P188.Along at hAlong ⊢
  filter_upwards [hAlong] with β hAt
  intro h t i sites
  refine ⟨ρ, coefficientRgMovingScale P.hRun.selection.B.val
    P.hRun.selection.q.val β + P.hRun.selection.B.val * ρ, hρ, ?_⟩
  exact hAt h t i sites ρ hρR

/-- The selected seed clause gives the positive-radius 
marked-norm input on the retained sector-law trajectory. The equality in
`P.hRun.run_eq` is used to transport the selected run to that same trace
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem packet9SelectedP188SeedFirstClauseOn_positiveRadiusMarkedBulkInputOn
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hSeed : Packet9SelectedP188SeedFirstClauseOn P) :
    Packet8AtomicEventuallyOn P
      (fun A _ => A.trajectory.PositiveRadiusMarkedBulkInput) := by
  obtain ⟨R, hR, hAlong⟩ := hSeed
  let ρ : ℝ≥0 := R / 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact div_pos hR (by norm_num)
  have hρR : ρ ≤ R := by
    dsimp [ρ]
    exact half_le_self hR.le
  obtain ⟨βseed, hβseed⟩ := Filter.eventually_atTop.mp hAlong
  refine Filter.eventually_atTop.mpr
    ⟨max ((packet8_stoppedReference_of_packet5On P).base) (max P.hRun.cutoff βseed), ?_⟩
  intro β₀ hβ₀ hbase β hβ hb x y hx
  have hmid : max P.hRun.cutoff βseed ≤ β₀ :=
    (le_max_right _ _).trans hβ₀
  have hcut : P.hRun.cutoff ≤ β₀ := (le_max_left _ _).trans hmid
  have hseedβ : βseed ≤ β := by
    have hβ₀β : β₀ ≤ β := (le_max_right _ _).trans hβ
    exact ((le_max_right P.hRun.cutoff βseed).trans hmid).trans hβ₀β
  have hbnd : βseed ≤ β := hseedβ
  have hβG : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hcut).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff hβG hb hx
  let chart := P.toPacket10SectorLawStoppedProducerInputsOn.pressureChart
    β A.stopped hb x y hx
  let i : P.weights.weights :=
    ⟨chart.data.weights A.point.val A.point.property,
      chart.weights_mem A.point.val A.point.property⟩
  change A.trajectory.PositiveRadiusMarkedBulkInput
  have hseedAt := hβseed β hbnd
  obtain ⟨hS, sites, hd, hRunEq⟩ := P.hRun.run_eq β hβG hb x y hx
  have hmarked := hseedAt hS ⟨(x, y), hx⟩ i sites ρ hρR
  have htrace : A.trajectory = hd ▸ P188.run P.hRun.selection β hS
      ⟨(x, y), hx⟩ i sites := by
    exact (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff hβG hb hx).trans hRunEq
  have hcast (d : ℝ) (hd' : coefficientRgMovingScale P.hRun.selection.B.val
      P.hRun.selection.q.val β = d) :
      firstBulkSourceMarkedNorm (hd' ▸ P188.run P.hRun.selection β hS
        ⟨(x, y), hx⟩ i sites).bulk
          (hd' ▸ P188.run P.hRun.selection β hS ⟨(x, y), hx⟩ i sites).spatialWeight
          (hd' ▸ P188.run P.hRun.selection β hS ⟨(x, y), hx⟩ i sites).fieldWeight ρ ≤
        ENNReal.ofReal (d + P.hRun.selection.B.val * ρ) := by
    cases hd'
    exact hmarked
  rw [htrace]
  refine ⟨ρ, P.nativeScale β ⟨(x, y), hx⟩ +
    P.hRun.selection.B.val * (ρ : ℝ), hρ, ?_⟩
  exact hcast _ hd

/-- The stopped producer exposes the seed clause and the complete
support-indexed native source-shell estimate on the same selected run
(Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem packet9SelectedNativeSourceShellByEdgeSetOn_and_seed_of_approvedInputs
    {F : Family} (hF : Admissible F)
    (hL : TiltedIsing.Impl.Dimers.FreeLiquidLawExistenceInput)
    (hP : TiltedIsing.Impl.Dimers.HoneycombTorusParitySignInput)
    (hBulk : TiltedIsing.Impl.Dimers.WeightedBulkLocalStatisticsInput)
    (hBrouwer : BrouwerFixedPointInput)
    (hksw : TiltedIsing.KSWDraft.Theorem1Statement)
    (hPrinted : GMT17Proposition10Input) :
    ∃ P : Packet10SectorLawStoppedProducerInputsForP8On F hF,
      Packet9SelectedP188SeedFirstClauseOn P ∧
        Packet9SelectedNativeSourceShellByEdgeSetOn P := by
  obtain ⟨P, _, _, _, _, _, _, _, hShell, _, _, _, hSeed⟩ :=
    packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndMarkedSeed
      hF hL hP hBulk hBrouwer hksw hPrinted
  exact ⟨P, hSeed, hShell⟩

/-- If the older common-radius native shell estimate is available eventually along the selected
stopped trace, then the support-indexed contract is available on that same trace. -/
theorem packet9SelectedNativeSourceShellByEdgeSetOn_of_sourceShellSummabilityOn
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (h : Packet8AtomicEventuallyOn P (fun A _ => A.trajectory.SourceShellSummability)) :
    Packet9SelectedNativeSourceShellByEdgeSetOn P := by
  filter_upwards [h] with β₀ hAt
  intro hbase β hβ hb x y hx
  exact Packet8NativeTrajectoryAt.sourceShellSummabilityByEdgeSet_of_sourceShellSummability
    (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
    (hAt hbase β hβ hb x y hx)

end Weak51
end TiltedIsing.Impl.RG

end
