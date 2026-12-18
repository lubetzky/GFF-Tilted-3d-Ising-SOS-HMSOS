-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTransportedShellLimitsOnShortLag
import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn
import Mathlib.Tactic

public section

open Filter Set TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.Packet7R1
open FiniteWindow

private theorem on_selectedTrace_of_chartUniform
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ)
    (Q : AdaptedInfraredCutoffData → ℝ → (Fin 3 → Bool → ℂ) → Prop)
    (hCharts : ∃ d > (0 : ℝ), ∀ (i : P.weights.weights ×
        DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b) (g : ℝ), |g| < d →
      ∀ c : Fin 3 → Bool → ℂ,
        Q (packet7C3SelectedChart P.hRun.selection.P i) g c) :
    Packet8AtomicEventuallyOn P fun A J =>
      let D := A.trajectory.native
      let R := packet7C3ReferenceDensityHistory D J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
      let u := R.coupling A.trajectory.quarticLimit
      ∀ densityAt : Packet8NativeSelectedDensityAt A.matched R C,
        let c := packet9ChiralityTransport D densityAt.c
        Q D u c := by
  classical
  obtain ⟨d, hd, hCharts⟩ := hCharts
  let sel := P.hRun.selection
  obtain ⟨Bscale, qscale, hq, hScale⟩ := P.nativeScale_decay
  obtain ⟨βScale, hScale⟩ := Filter.eventually_atTop.mp hScale
  have hRate : Tendsto (fun β : ℝ => |C| * coefficientRgMovingScale Bscale qscale β)
      atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using
      (firstBulkRate_tendsto_zero Bscale qscale hq).const_mul |C|
  obtain ⟨βRate, hRate⟩ := Filter.eventually_atTop.mp (hRate.eventually_lt_const hd)
  unfold Packet8AtomicEventuallyOn
  filter_upwards [Filter.eventually_ge_atTop (max βScale (max βRate P.hRun.cutoff))]
    with β₀ hFloor
  intro hbase
  unfold Packet8AtomicAtOn
  dsimp only
  intro β hβ hb x y hx densityAt
  have hBetaScaleAtBeta0 : βScale ≤ β₀ := (le_max_left _ _).trans hFloor
  have hBetaRateAtBeta0 : βRate ≤ β₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hFloor
  have hBetaCutoffAtBeta0 : P.hRun.cutoff ≤ β₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hFloor
  have hβ₀ : β₀ ≤ β := (le_max_right _ _).trans hβ
  have hβScale : βScale ≤ β := hBetaScaleAtBeta0.trans hβ₀
  have hβRate : βRate ≤ β := hBetaRateAtBeta0.trans hβ₀
  have hCutoff := hBetaCutoffAtBeta0
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutoff).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let R := packet7C3ReferenceDensityHistory D J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  let u := R.coupling A.trajectory.quarticLimit
  have hChart : ∃ i : P.weights.weights × DressedSourceParameter sel.s.val sel.b,
      D = packet7C3SelectedChart sel.P i := by
    let A' := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff hβRun hb hx
    let chart := P.pressureChart β A'.stopped hb x y hx
    let i : P.weights.weights :=
      ⟨chart.data.weights A'.point.val A'.point.property,
        chart.weights_mem A'.point.val A'.point.property⟩
    obtain ⟨hS, sites, hd, heq⟩ := P.hRun.run_eq β hβRun hb x y hx
    let T := P188.run sel β hS ⟨(x, y), hx⟩ i sites
    refine ⟨⟨i, T.parameter⟩, ?_⟩
    change A.trajectory.native = T.native
    have hTrace : A = A' := by
      unfold A A' packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
      rfl
    rw [hTrace]
    change (P.trajectory β A'.stopped hb x y hx A'.point.val A'.point.property).val =
      (hd ▸ T) at heq
    have hcast (d : ℝ) (e : coefficientRgMovingScale sel.B.val sel.q.val β = d) :
        (e ▸ T : Packet8NativeTrajectoryAt hb hx i.val d).native = T.native := by
      cases e
      rfl
    exact (congrArg Packet8NativeTrajectoryAt.native heq).trans (hcast _ hd)
  obtain ⟨_, _, hdd, _⟩ := P.hRun.run_eq β hβRun hb x y hx
  have hNativeScaleNonneg : 0 ≤ P.nativeScale β ⟨(x, y), hx⟩ := by
    rw [← hdd]
    simp only [coefficientRgMovingScale]
    exact le_of_lt (mul_pos sel.B.property (Real.exp_pos _))
  have hScaleβ := hScale β hβScale ⟨(x, y), hx⟩
  have hUSmallAbs : |u| ≤ |C| * coefficientRgMovingScale Bscale qscale β := by
    calc
      |u| = |R.coupling A.trajectory.quarticLimit| := rfl
      _ ≤ C * P.nativeScale β ⟨(x, y), hx⟩ := densityAt.coupling_small
      _ ≤ |C| * P.nativeScale β ⟨(x, y), hx⟩ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hNativeScaleNonneg
      _ ≤ |C| * coefficientRgMovingScale Bscale qscale β :=
        mul_le_mul_of_nonneg_left hScaleβ (abs_nonneg C)
  have hUSmall : |u| < d := hUSmallAbs.trans_lt (hRate β hβRate)
  obtain ⟨i, hi⟩ := hChart
  have key : ∀ D' : AdaptedInfraredCutoffData, D' = packet7C3SelectedChart sel.P i →
      Q (packet7C3SelectedChart sel.P i) u
        (packet9ChiralityTransport D' densityAt.c) →
      Q D' u (packet9ChiralityTransport D' densityAt.c) := by
    intro D' h
    subst h
    exact id
  exact key D hi (hCharts i u hUSmall _)

/-- The transported shell limits supply the reference telescope binder on the
canonical ShortLag leaf at the matched coupling and chirality transport. -/
theorem packet9StagedTransportedShellLimits_on_canonicalLeaf
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) (C : ℝ) :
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
    ∀ (F : Family) (hF : Admissible F),
    Packet8AtomicEventuallyOn (I F hF) fun A J =>
      let D := A.trajectory.native
      let R := packet7C3ReferenceDensityHistory D J.inverse _
        (packet8_stoppedReference_of_packet5On (I F hF)).radius_pos J.field_pos
      let u := R.coupling A.trajectory.quarticLimit
      ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C),
        let c := packet9ChiralityTransport D (Classical.choice hd).c
        Packet9StagedTransportedShellLimits D u c := by
  intro ε hε hsmall hSelected I F hF
  have h := on_selectedTrace_of_chartUniform (I F hF) C Packet9StagedTransportedShellLimits
    (by
      obtain ⟨d, hd, _, _, _, h⟩ :=
        packet9OccurrenceRowsM_and_transportedShellLimits_on_canonicalShortLag hBulk hL hksw hPrinted F hF
      exact ⟨d, hd, fun i u hu c => ((h i u hu).2.2 c).1⟩)
  unfold Packet8AtomicEventuallyOn at h ⊢
  filter_upwards [h] with β₀ hβ₀
  intro hbase
  have h' := hβ₀ hbase
  unfold Packet8AtomicAtOn at h' ⊢
  dsimp only at h' ⊢
  intro β hβ hb x y hx hd
  exact h' β hβ hb x y hx (Classical.choice hd)

end TiltedIsing.Impl.RG.Weak51
