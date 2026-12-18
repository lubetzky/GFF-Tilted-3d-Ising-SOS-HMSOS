-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFirstFiniteKinetic
public import TiltedIsing.Impl.Reference.NativeKineticDiscStep
import TiltedIsing.Impl.Reference.PositionUVKineticDiscBound
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # Bounded holomorphic kinetic tests at depths zero and one -/

public section

open Filter Set Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The UV and first receiving kinetic tests are bounded and holomorphic
on a single open disc for the selected charts. -/
theorem selectedPositionOrdinaryFirstKinetic_holomorphic_bounded_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let K (j : ℕ) (L : ℝ) (g : ℂ) := nativeKineticTestTwo c L
        (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L)
      ∀ j ≤ 1, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop,
        AnalyticOnNhd ℂ (K j L) (ball 0 d) ∧ ∀ g ∈ ball (0 : ℂ) d, ‖K j L g‖ ≤ M := by
  obtain ⟨a, ha, hAnalytic⟩ := selectedNativeUV_readout_analyticOnNhd_on_disc P
  obtain ⟨m, hm, hBound₀⟩ := selectedNativeUV_kineticTest_bounded_on_disc P
  obtain ⟨n, hn, hBound₁⟩ := selectedPositionOrdinaryFirstKinetic_bounded_on_disc P
  obtain ⟨r, _, hr, _, hSmall⟩ := selectedNativeUV_kinetic_le P
  let l := s.val / (4 * (1 + b * s.val))
  let W₀ := Icc l (1/2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : W₀ ⊆ Ioi 0 := fun _ w => hl.trans_le w.1
  obtain ⟨γ, _, hγ, _, hUV⟩ := nativeOrdinaryUVRestart_kinetic_on_compact W₀ isCompact_Icc hpos
  let d := min (min a m) (min (min n r) (γ*s.val^2))
  have hd : 0 < d := lt_min (lt_min ha hm) (lt_min (lt_min hn hr) (mul_pos hγ (pow_pos s.property 2)))
  have hda : d ≤ a := (min_le_left ..).trans (min_le_left ..)
  have hdm : d ≤ m := (min_le_left ..).trans (min_le_right ..)
  have hdn : d ≤ n := (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  have hdr : d ≤ r := (min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hdγ : d ≤ γ*s.val^2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨d, hd, ?_⟩
  intro i D c Q K
  obtain ⟨M₀, hM₀, hB₀⟩ := hBound₀ i
  have hA := (hAnalytic i).mono fun _ hL f => (hL f).mono (ball_subset_ball hda)
  have hK₀ : ∀ᶠ L : ℝ in atTop, AnalyticOnNhd ℂ (K 0 L) (ball 0 d) ∧
      ∀ g ∈ ball (0 : ℂ) d, ‖K 0 L g‖ ≤ M₀ := by
    filter_upwards [hA, hB₀] with L hAL hBL
    exact ⟨hAL (nativeKineticTestTwo c L), fun g hg => hBL g (ball_subset_ball hdm hg)⟩
  have hLim g (hg : g ∈ ball (0 : ℂ) d) : ∃ k, Tendsto (fun L => K 0 L g) atTop (𝓝 k) := by
    obtain ⟨J, _, hJ⟩ := hUV D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    have hG := (norm_selected_div_discriminant_le P i g).trans_lt
      ((div_lt_iff₀ (pow_pos s.property 2)).2 ((mem_ball_zero_iff.mp hg).trans_le hdγ))
    refine ⟨J g, ?_⟩
    simp only [K, nativeKineticTestTwo_eq_grad]
    change Tendsto (fun L => ((finiteLocalValues c L
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L)).grad 1).2)
      atTop (𝓝 (J g))
    exact (hJ g hG).1
  have hDiv := nativeDivisor_differentiableOn_ball_of_boundedKineticTests D 0 hM₀
    (hK₀.mono fun _ hL => ⟨hL.1.differentiableOn, hL.2⟩) hLim
  have hDiff : DifferentiableOn ℂ (fun g => nativeStepRatio D g 0) (ball 0 d) :=
    (hDiv.sub_const 1).congr fun g _ => by simp only [nativeDivisor, nativeStepRatio, add_sub_cancel_left]
  obtain ⟨M₁, hM₁, hB₁⟩ := hBound₁ i
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact ⟨M₀, hM₀, hK₀⟩
  have heq : j = 1 := by omega
  subst j
  refine ⟨M₁, hM₁, ?_⟩
  filter_upwards [hA, hB₁] with L hAL hBL
  refine ⟨?_, fun g hg => (hBL g ((mem_ball_zero_iff.mp hg).trans_le hdn)).1⟩
  intro g hg
  exact nativePotential_succ_analyticAt_of_receivingVacuum D L 0 (fun f => hAL f g hg)
    (hDiff.analyticAt (isOpen_ball.mem_nhds hg)) (hSmall i g ((mem_ball_zero_iff.mp hg).trans_le hdr)).2.1
    (hBL g ((mem_ball_zero_iff.mp hg).trans_le hdn)).2 (nativeKineticTestTwo c L)

end TiltedIsing.Impl.Reference.Packet7R1
