-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsOn
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.NativeField

/-! # Estimates from the alignment of the stopped sector law -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

variable {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsOn F}

private theorem stopped_scale_decay (hRun : Packet10StoppedP188AlignmentOn hF P) :
    ∃ B q : ℝ, 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K,
      P.nativeScale β ξ ≤ coefficientRgMovingScale B q β := by
  let S := hRun.selection
  refine ⟨S.B.val, S.q.val, S.q.property, eventually_atTop.mpr ⟨max S.start
    (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P hRun.cutoff).threshold, ?_⟩⟩
  intro β hβ ξ
  obtain ⟨_, _, hd, _⟩ := hRun.run_eq β ((le_max_right ..).trans hβ)
    (S.cold β ((le_max_left ..).trans hβ)) ξ.val.1 ξ.val.2 ξ.property
  exact hd.ge

private theorem stopped_native_chart (hRun : Packet10StoppedP188AlignmentOn hF P)
    (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF P hRun.cutoff).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K) :
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
      F hF P hRun.cutoff hβ hb hx
    ∃ i, A.trajectory.native = packet7C3SelectedChart hRun.selection.P i := by
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    F hF P hRun.cutoff hβ hb hx
  let chart := P.pressureChart β A.stopped hb x y hx
  let i : P.weights.weights :=
    ⟨chart.data.weights A.point.val A.point.property, chart.weights_mem A.point.val A.point.property⟩
  change ∃ j, A.trajectory.native = packet7C3SelectedChart hRun.selection.P j
  obtain ⟨hS, sites, hd, heq⟩ := hRun.run_eq β hβ hb x y hx
  let T := P188.run hRun.selection β hS ⟨(x, y), hx⟩ i sites
  refine ⟨⟨i, T.parameter⟩, ?_⟩
  change A.trajectory.native = T.native
  change (P.trajectory β A.stopped hb x y hx A.point.val A.point.property).val =
    (hd ▸ T) at heq
  have hcast (d : ℝ) (e : coefficientRgMovingScale hRun.selection.B.val
      hRun.selection.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx i.val d).native = T.native := by
    cases e
    rfl
  exact (congrArg Packet8NativeTrajectoryAt.native heq).trans (hcast _ hd)

/-- Restrict the chart estimates of the fixed member to the stopped trace. -/
@[expose] noncomputable def Packet10SectorLawStoppedProducerInputsForP8On.of_alignment
    (P : Packet10SectorLawStoppedProducerInputsOn F) (hRun : Packet10StoppedP188AlignmentOn hF P)
    (hDisc : ∀ i, hRun.selection.s.val ^ 2 ≤
      (packet7C3Parameters (packet7C3SelectedChart hRun.selection.P i)).discriminant)
    (hR0 : Packet7C3NativeCouplingSelection (packet7C3SelectedChart hRun.selection.P))
    (hR1 : ∃ r : ℝ, 0 < r ∧ ∀ i (g : ℝ), |g| < r → ∀ j,
      (nativeDivisor (packet7C3SelectedChart hRun.selection.P i) g j).im = 0 ∧
        ‖nativeDivisor (packet7C3SelectedChart hRun.selection.P i) g j - 1‖ < 1) :
    Packet10SectorLawStoppedProducerInputsForP8On F hF where
  toPacket10SectorLawStoppedProducerInputsOn := P
  hRun := hRun
  nativeScale_decay := by exact stopped_scale_decay hRun
  discriminant_floor := by
    refine ⟨4 * Real.pi * hRun.selection.s.val ^ 2, hRun.cutoff,
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hRun.selection.s.property 2), ?_⟩
    intro β hβ hb x y hx A
    obtain ⟨i, hi⟩ := stopped_native_chart hRun β hβ hb x y hx
    rw [show A.trajectory.native = _ from hi]
    exact mul_le_mul_of_nonneg_left (hDisc i) (by positivity)
  reference_estimates := by
    refine ⟨hRun.cutoff, ?_⟩
    intro Q I D
    have hCharts (a : I) : ∃ i, D a = packet7C3SelectedChart hRun.selection.P i :=
      stopped_native_chart hRun a.1.val a.1.property.1 a.1.property.2
        a.2.val.1 a.2.val.2 a.2.property
    constructor
    · obtain ⟨r, s, C, hr, hs, hC, hChartsR0⟩ := hR0
      refine ⟨r, s, C, hr, hs, hC, fun a => ?_⟩
      obtain ⟨i, hi⟩ := hCharts a
      rw [hi]
      exact hChartsR0 i
    · obtain ⟨r, hr, hDivisor⟩ := hR1
      refine ⟨r, hr, fun a g hg => ?_⟩
      obtain ⟨i, hi⟩ := hCharts a
      rw [hi]
      exact nativeField_pos_of_divisors (hDivisor i g hg)

end TiltedIsing.Impl.RG.Weak51
