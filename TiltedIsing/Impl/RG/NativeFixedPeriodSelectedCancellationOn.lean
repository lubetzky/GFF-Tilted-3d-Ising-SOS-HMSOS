-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodSelectedCancellation
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Fixed-period cancellation on the matched stopped trace -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Height GMT20Parameters

/-- The matched density's coupling is eventually inside the common Ward
disc on the same selected chart. The temperature threshold is uniform over
the eligible trace points and precedes all annular test profiles. -/
theorem packet9_fixedPeriodCancellation_on_selectedTrace
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ) :
    Packet8AtomicEventuallyOn P fun A J =>
      let D := A.trajectory.native
      let R := packet7C3ReferenceDensityHistory D J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
      let u := R.coupling A.trajectory.quarticLimit
      ∀ densityAt : Packet8NativeSelectedDensityAt A.matched R C,
        let c := packet9ChiralityTransport D densityAt.c
        Packet9NativeFixedPeriodCancellationAllPeriodOn D u c ∧
          ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∀ a : Fin m → EdgeSourceProfiles,
            Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, ∀ L : ℝ, 1 ≤ L →
            Tendsto (packet9FiniteCumulant D u
              (fun j ω => packet9TransportedSourceR c (a j) k ω) L) atTop (𝓝 0) := by
  classical
  let sel := P.hRun.selection
  let M := sel.P
  obtain ⟨r, hr, hCancel⟩ := packet9_fixedPeriodCancellation_uniform_of_selectedMember M
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hRate : Tendsto (fun β : ℝ => |C| * coefficientRgMovingScale B q β) atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale, mul_assoc] using
      firstBulkRate_tendsto_zero (|C| * B) q hq
  have hRadius : 0 < sel.s.val ^ 2 * r := mul_pos (pow_pos sel.s.property 2) hr
  obtain ⟨βScale, hScale⟩ := Filter.eventually_atTop.mp hScale
  obtain ⟨βRate, hRate⟩ := Filter.eventually_atTop.mp (hRate.eventually_lt_const hRadius)
  simp only [Packet8AtomicEventuallyOn, Packet8AtomicAtOn]
  filter_upwards [eventually_ge_atTop (max P.hRun.cutoff (max βScale βRate))] with β₀ hFloor
  intro hbase β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let R := packet7C3ReferenceDensityHistory D J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  let u := R.coupling A.trajectory.quarticLimit
  intro densityAt
  have hcut : P.hRun.cutoff ≤ β₀ := (le_max_left _ _).trans hFloor
  have hβ₀ : β₀ ≤ β := (le_max_right _ _).trans hβ
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hcut).trans hβ
  let A' := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff hβRun hb hx
  let chart := P.pressureChart β A'.stopped hb x y hx
  let i : P.weights.weights :=
    ⟨chart.data.weights A'.point.val A'.point.property,
      chart.weights_mem A'.point.val A'.point.property⟩
  obtain ⟨hS, sites, hd, heq⟩ := P.hRun.run_eq β hβRun hb x y hx
  let T := P188.run sel β hS ⟨(x, y), hx⟩ i sites
  have hTrace : A = A' := by
    unfold A A' packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    rfl
  change (P.trajectory β A'.stopped hb x y hx A'.point.val A'.point.property).val =
    (hd ▸ T) at heq
  have hcast (d : ℝ) (e : coefficientRgMovingScale sel.B.val sel.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx i.val d).native = T.native := by
    cases e
    rfl
  have hChart : D = packet7C3SelectedChart M (i, T.parameter) := by
    change A.trajectory.native = T.native
    rw [hTrace]
    exact (congrArg Packet8NativeTrajectoryAt.native heq).trans (hcast _ hd)
  have hNonneg : 0 ≤ P.nativeScale β ⟨(x, y), hx⟩ := by
    rw [← hd]
    exact (mul_pos sel.B.property (Real.exp_pos _)).le
  have hβScale : βScale ≤ β :=
    (le_max_left βScale βRate).trans ((le_max_right _ _).trans (hFloor.trans hβ₀))
  have hβRate : βRate ≤ β :=
    (le_max_right βScale βRate).trans ((le_max_right _ _).trans (hFloor.trans hβ₀))
  have hu : |u| ≤ sel.s.val ^ 2 * r := calc
    |u| ≤ C * P.nativeScale β ⟨(x, y), hx⟩ := densityAt.coupling_small
    _ ≤ |C| * P.nativeScale β ⟨(x, y), hx⟩ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hNonneg
    _ ≤ |C| * coefficientRgMovingScale B q β :=
      mul_le_mul_of_nonneg_left (hScale β hβScale ⟨(x, y), hx⟩) (abs_nonneg C)
    _ ≤ sel.s.val ^ 2 * r := (hRate β hβRate).le
  have h := hCancel (i, T.parameter) u (packet9ChiralityTransport D densityAt.c) hu
  rw [← hChart] at h
  exact h

end TiltedIsing.Impl.RG.Weak51
