-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
public import TiltedIsing.Impl.Reference.W4DepthOneJointState
public import TiltedIsing.Impl.Reference.C3QuarticRestartVolume
import Mathlib.Tactic

/-! # The actual ordinary input bound of the depth-one base -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- At shell zero the actual ordinary input `bulk` of the selected endpoint is
bounded linearly in the coupling, for every degree weight `ρ`, on a coupling
disc and for every spatial exponent below a threshold. -/
theorem packet7W4_ordinaryBulkZero_normAt_le
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η r C : ℝ, 0 < η ∧ 0 < r ∧ 0 < C ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) r,
        (bulk (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt
          κ ρ (infraredScale (packet7C3SelectedChart P i).shell 0) ≤
        ENNReal.ofReal (C * ‖g‖) := by
  classical
  let G := packet7C3SelectedChart P i
  let σ := infraredScale G.shell 0
  have hσ : 0 < σ := div_pos G.shell.dStar.property (by positivity)
  obtain ⟨η, R, Cs, hη, hR, hCs, hSeed⟩ := selectedOrdinarySeed_normAt_le P i ρ hρ
  obtain ⟨r₁, hr₁, hratio⟩ := packet7W4_selectedInitialRatio_le_on_disc G
  have hs₀ : 0 < packet7InitialRadius G / 2 := (packet7C3_selectedTopCarrier G).1
  obtain ⟨Rq, Aq, hRq, hAq, hQuartic⟩ := packet7C3ComplexQuartic_zeroStop_on_compact
    {packet7InitialRadius G / 2} isCompact_singleton (singleton_subset_iff.mpr hs₀)
    (packet7C3Parameters G).discriminant (packet7C3Parameters G).discriminant_pos
  have hq := (hQuartic G rfl le_rfl).2.2
  let L := 6 * ρ ^ 2 + ρ ^ 4
  have hL : 0 ≤ L := by positivity
  refine ⟨η, min (min R r₁) Rq, L * Aq + Cs, hη, lt_min (lt_min hR hr₁) hRq,
    by positivity, ?_⟩
  intro κ hκ hκη g hg
  have hgR : ‖g‖ ≤ R := (mem_ball_zero_iff.mp hg).le.trans
    ((min_le_left _ _).trans (min_le_left _ _))
  have hg1 : g ∈ ball (0 : ℂ) r₁ := ball_subset_ball
    ((min_le_left _ _).trans (min_le_right _ _)) hg
  have hgq : g ∈ ball (0 : ℂ) Rq := ball_subset_ball (min_le_right _ _) hg
  have hζ : ‖(1 + packet7C3SelectedNativeRatios G g 0) - 1‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left]
    exact (hratio g hg1).trans (by norm_num)
  obtain ⟨_, hS⟩ := hSeed g hgR _ hζ
  rw [bulk_zero_eq]
  refine (JetKernel.add_normAt_le _ _ κ ρ σ hσ.le).trans ?_
  have hLoc := JetKernel.localize_normAt_le_of_coefficients_le G.shell.p κ ρ σ hσ
    ⟨0, 0, packet7C3ComplexQuartic G 0 g⟩ ‖packet7C3ComplexQuartic G 0 g‖ (norm_nonneg _)
    (fun w => by simp) (fun w a => by simp) le_rfl
  have hSeed' := ((packet7C3SampledOrdinarySeed G (selectedOrdinaryUVEndpoint P i g)
    (1 + packet7C3SelectedNativeRatios G g 0)).normAt_le_of_spatialWeight_le hσ.le hκη).trans hS
  refine (add_le_add hLoc hSeed').trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hL (norm_nonneg _)) (mul_nonneg hCs.le (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ L * (Aq * ‖g‖) + Cs * ‖g‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hq g hgq) hL) le_rfl
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
