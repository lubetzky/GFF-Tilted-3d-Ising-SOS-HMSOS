-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityCouplingOn
public import TiltedIsing.Impl.Reference.W4UniformChartBounds
import all TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Set Metric Packet3
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open scoped Topology

private theorem shortLag_initialRatio_le_at_chart
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), g ∈ ball 0 r →
        ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ B * ‖g‖ := by
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨r, B, hr, hB, h⟩ :=
    packet7C3WardUVRestart_kinetic_tendsto_on_compact K isCompact_Icc hpos
      (s.val ^ 2) (pow_pos s.property 2)
  refine ⟨r, B + 1, hr, by linarith, fun i g hg => ?_⟩
  let D := packet7C3SelectedChart P i
  obtain ⟨J, _, _, hJ⟩ := h D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i)
  have hRatio : nativeStepRatio D g 0 =
      (packet7C3Parameters D).scalarRatio
        (limitLocalValues (packet7InitialRadius D)
          (gmt20NativeUVRestart (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
            packet7Gaussian g)) := by
    unfold nativeStepRatio
    rw [gmt20NativePotential]
  rw [hRatio]
  exact (hJ g hg).2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g))

/-- The extra UV ratio in the first reference covariance costs the native
temperature scale, uniformly over the stopped selection. -/
theorem packet8_shortLagInitialRatio_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) :
    ∃ C > (0 : ℝ), Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
      ‖nativeStepRatio A.trajectory.native (J.inverse A.trajectory.quarticLimit) 0‖ ≤
        C * P.nativeScale β ⟨(x, y), hx⟩ := by
  obtain ⟨r, B, hr, hB, hChart⟩ := shortLag_initialRatio_le_at_chart P.hRun.selection.P
  obtain ⟨C, hC, hCoupling⟩ := packet8_atomicDensityCouplingAndQuarticOn_of_quarticOn P hQuartic
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  filter_upwards [stoppedDensityChartAndCoupling P hQuartic hr, hCoupling] with β₀ hChartAt hCouplingAt
  intro hbase β hβ hb x y hx
  obtain ⟨i, hi, hg⟩ := hChartAt hbase β hβ hb x y hx
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).trajectory
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx).inverse T.quarticLimit
  change ‖nativeStepRatio T.native g 0‖ ≤ _
  rw [hi]
  have hgr : (g : ℂ) ∈ ball 0 r := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hgd := (hCouplingAt hbase β hβ hb x y hx).1
  rw [mul_assoc]
  refine (hChart i g hgr).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hgd

end TiltedIsing.Impl.RG.Weak51
