-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVBound
public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn

import TiltedIsing.Impl.Reference.W4UniformChartBounds
import Mathlib.Tactic

/-! # Reference ultraviolet testing on the selected stopped run -/

public section

open Filter Set TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The compact UV coupling disc eventually contains the matched
coupling of the same stopped trajectory used in the response. -/
theorem packet9RouteBReferenceUVBound_on_selected
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    Packet8AtomicEventuallyOn P fun A J =>
      let D := A.trajectory.native
      let R := packet7C3ReferenceDensityHistory D J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
      let u := R.coupling A.trajectory.quarticLimit
      ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C),
        Packet9RouteBReferenceUVBound D u (packet9ChiralityTransport D (Classical.choice hd).c) := by
  classical
  let sel := P.hRun.selection
  let M := sel.P
  let lo := sel.s.val / (4 * (1 + sel.b * sel.s.val))
  let d₀ := sel.s.val ^ 2
  have hlo : 0 < lo := by
    dsimp [lo]
    exact div_pos sel.s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg M.hb.le sel.s.property.le)))
  have hd₀ : 0 < d₀ := pow_pos sel.s.property 2
  obtain ⟨radius, hRadius, hUV⟩ := packet9RouteBReferenceUVBound_of_smallCoupling
    (hi := 1 / 2) hlo hd₀ ε hε hsmall
  obtain ⟨Bscale, qscale, hq, hScale⟩ := P.nativeScale_decay
  obtain ⟨βScale, hScale⟩ := Filter.eventually_atTop.mp hScale
  have hRate : Tendsto (fun β : ℝ => |C| * coefficientRgMovingScale Bscale qscale β)
      atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using
      (firstBulkRate_tendsto_zero Bscale qscale hq).const_mul |C|
  obtain ⟨βRate, hRate⟩ := Filter.eventually_atTop.mp
    (hRate.eventually_lt_const (NNReal.coe_pos.mpr hRadius))
  unfold Packet8AtomicEventuallyOn
  filter_upwards [Filter.eventually_ge_atTop (max βScale (max βRate P.hRun.cutoff))]
    with β₀ hFloor
  intro hbase β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let R := packet7C3ReferenceDensityHistory D J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  let u := R.coupling A.trajectory.quarticLimit
  change ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C),
    Packet9RouteBReferenceUVBound D u (packet9ChiralityTransport D (Classical.choice hd).c)
  intro hd
  let densityAt := Classical.choice hd
  have hβ₀ : β₀ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hβScale, hβRest⟩ := max_le_iff.mp (hFloor.trans hβ₀)
  obtain ⟨hβRate, hβCutoff⟩ := max_le_iff.mp hβRest
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff).threshold ≤ β := by
    have hβ' := hβ
    change max _ β₀ ≤ β at hβ'
    change max _ P.hRun.cutoff ≤ β
    exact max_le ((le_max_left _ _).trans hβ') hβCutoff
  let A' := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff hβRun hb hx
  let chart := P.pressureChart β A'.stopped hb x y hx
  let i : P.weights.weights :=
    ⟨chart.data.weights A'.point.val A'.point.property,
      chart.weights_mem A'.point.val A'.point.property⟩
  obtain ⟨hS, sites, hs, heq⟩ := P.hRun.run_eq β hβRun hb x y hx
  let T := P188.run sel β hS ⟨(x, y), hx⟩ i sites
  have hTrace : A = A' := by
    unfold A A'
    rfl
  change (P.trajectory β A'.stopped hb x y hx A'.point.val A'.point.property).val = (hs ▸ T) at heq
  have hcast (d : ℝ) (e : coefficientRgMovingScale sel.B.val sel.q.val β = d) :
      (e ▸ T : Packet8NativeTrajectoryAt hb hx i.val d).native = T.native := by
    cases e
    rfl
  have hChart : D = packet7C3SelectedChart M (i, T.parameter) := by
    change A.trajectory.native = T.native
    rw [hTrace]
    exact (congrArg Packet8NativeTrajectoryAt.native heq).trans (hcast _ hs)
  have hWidth : packet7InitialRadius D / 2 ∈ Icc lo (1 / 2) := by
    rw [hChart]
    exact (packet7C3SelectedChart_gaussianWidth_mem_compact M (i, T.parameter)).2
  have hDisc : d₀ ≤ (packet7C3Parameters D).discriminant := by
    rw [hChart]
    exact packet7W4_selectedChart_discriminant_ge M (i, T.parameter)
  have hScale₀ : 0 ≤ P.nativeScale β ⟨(x, y), hx⟩ := by
    rw [← hs]
    exact (mul_pos sel.B.property (Real.exp_pos _)).le
  have hU : |u| ≤ |C| * coefficientRgMovingScale Bscale qscale β := by
    calc
      |u| ≤ C * P.nativeScale β ⟨(x, y), hx⟩ := densityAt.coupling_small
      _ ≤ |C| * P.nativeScale β ⟨(x, y), hx⟩ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hScale₀
      _ ≤ _ := mul_le_mul_of_nonneg_left (hScale β hβScale ⟨(x, y), hx⟩) (abs_nonneg _)
  have hu : ‖(u : ℂ)‖₊ < radius := by
    apply NNReal.coe_lt_coe.mp
    rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
    exact hU.trans_lt (hRate β hβRate)
  exact hUV D hWidth hDisc u hu _

end TiltedIsing.Impl.RG.Weak51
end
