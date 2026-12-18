-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeKineticHolomorphy
import TiltedIsing.Impl.Reference.PositionUVKineticDiscBound
import TiltedIsing.Impl.Reference.NativeKineticDiscStep
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # The carry assembly with the actual UV probe and UV holomorphy -/

public section

open Filter Topology Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- The common-disc carry assembly uses the actual UV bound, limit and
holomorphy. At positive depths it needs the uniform vacuum and kinetic
bounds on the same disc, and the pointwise volume limits. -/
theorem selectedNativeAllDepthComparison_of_scalarEndpoint_and_uniformPositiveDepthBounds
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (d F Q H : ℝ), 0 < d → 0 ≤ F → 0 ≤ Q → 0 ≤ H →
        let D := packet7C3SelectedChart P
        let K i (j : ℕ) (L : ℝ) (g : ℂ) := nativeKineticTestTwo (packet7InitialRadius (D i)) L
          (gmt20NativePotential (packet7C3Parameters (D i)) packet7C3UVProfile
            (packet7InitialRadius (D i)) packet7Gaussian g j L)
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ H * ‖g‖) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖packet7C3ComplexQuartic (D i) j g‖ ≤ Q * ‖g‖) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖packet7C3ComplexQuartic (D i) (j+1) g -
          packet7C3ComplexQuartic (D i) j g‖ ≤ Q * ‖g‖ * decay (1/2)^j) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖nativeStepRatio (D i) g (j+1) -
          criticalComplexPrefixScalar (D i) j
            (fun k => packet7C3ComplexQuartic (D i) k.val g, fun k => nativeStepRatio (D i) g k.val)‖ ≤
              F * ‖g‖ * decay (3/4)^j) →
        (∀ i j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
          nativeReceivingVacuum (D i) g L j ≠ 0) →
        (∀ i j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
          ‖K i (j+1) L g‖ ≤ M) →
        (∀ i j g, g ∈ ball (0 : ℂ) d → ∃ k, Tendsto (fun L => K i (j+1) L g) atTop (𝓝 k)) →
        ∃ δ A : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < A ∧ ∀ i,
          (∀ g : ℝ, |g| < δ → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
            ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
          (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 δ)) ∧
          ∀ j g, g ∈ ball (0 : ℂ) δ →
            ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
            ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j := by
  obtain ⟨S, hS, hAll⟩ := selectedNativeAllDepthComparison_of_scalarEndpoint_and_boundedKineticTests
    support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hcap d F Q H hd hF hQ hH D K hz hq hInc hEndpoint hVac hBounds hLimits
  obtain ⟨a, ha, hAnalytic⟩ := selectedNativeUV_readout_analyticOnNhd_on_disc P
  obtain ⟨m, hm, hBound₀⟩ := selectedNativeUV_kineticTest_bounded_on_disc P
  let l := s.val / (4 * (1 + b * s.val))
  let W₀ := Icc l (1/2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : W₀ ⊆ Ioi 0 := fun _ w => hl.trans_le w.1
  obtain ⟨γ, _, hγ, _, hUV⟩ := nativeOrdinaryUVRestart_kinetic_on_compact W₀ isCompact_Icc hpos
  let r := min d (min a (min m (min (γ*s.val^2) (1/(2*(H+1))))))
  have hr : 0 < r := lt_min hd (lt_min ha (lt_min hm
    (lt_min (mul_pos hγ (pow_pos s.property 2)) (by positivity))))
  have hrd : r ≤ d := min_le_left _ _
  have hra : r ≤ a := min_le_of_right_le (min_le_left _ _)
  have hrm : r ≤ m := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hrγ : r ≤ γ*s.val^2 :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hrH : r ≤ 1/(2*(H+1)) :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
  have hSub : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball hrd
  have hSize i j g (hg : g ∈ ball (0 : ℂ) r) : ‖nativeStepRatio (D i) g j‖ ≤ 1/2 := by
    have hh := (mem_ball_zero_iff.mp hg).le.trans hrH
    refine (hz i g (hSub hg) j).trans ?_
    calc
      H * ‖g‖ ≤ (H+1) * ‖g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (H+1) * (1/(2*(H+1))) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 1/2 := by field_simp
  have hB i j : ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ‖K i j L g‖ ≤ M := by
    cases j with
    | zero =>
      obtain ⟨M, hM, ht⟩ := hBound₀ i
      exact ⟨M, hM, ht.mono fun L hL g hg => hL g (ball_subset_ball hrm hg)⟩
    | succ j =>
      obtain ⟨M, hM, ht⟩ := hBounds i j
      exact ⟨M, hM, ht.mono fun L hL g hg => hL g (hSub hg)⟩
  have hLim i j g (hg : g ∈ ball (0 : ℂ) r) : ∃ k, Tendsto (fun L => K i j L g) atTop (𝓝 k) := by
    cases j with
    | zero =>
      obtain ⟨J, _, hJ⟩ := hUV (D i) (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
      have hG := (norm_selected_div_discriminant_le P i g).trans_lt
        ((div_lt_iff₀ (pow_pos s.property 2)).2 ((mem_ball_zero_iff.mp hg).trans_le hrγ))
      refine ⟨J g, ?_⟩
      simp only [K, nativeKineticTestTwo_eq_grad]
      change Tendsto (fun L => ((finiteLocalValues (packet7InitialRadius (D i)) L
        (gmt20NativeUVRestart (packet7C3Parameters (D i)) packet7C3UVProfile
          (packet7InitialRadius (D i)) packet7Gaussian g L)).grad 1).2) atTop (𝓝 (J g))
      exact (hJ g hG).1
    | succ j => exact hLimits i j g (hSub hg)
  have hFinite i j : ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (K i j L) (ball 0 r) ∧
      ∀ g ∈ ball (0 : ℂ) r, ‖K i j L g‖ ≤ M := by
    have ⟨M, hM, hBound⟩ := hB i j
    have hV := (nativeKinetic_holomorphy_of_uniformVacua_and_bounds (D i) r
      ((hAnalytic i).mono fun _ hL f => (hL f).mono (ball_subset_ball hra))
      (fun k => (hVac i k).mono fun _ hL g hg => hL g (hSub hg))
      (hSize i) (hB i) (hLim i) j).1
    refine ⟨M, hM, ?_⟩
    filter_upwards [hV, hBound] with L hL hBL
    exact ⟨(hL (nativeKineticTestTwo (packet7InitialRadius (D i)) L)).differentiableOn, hBL⟩
  obtain ⟨δ, A, hδ, hδr, hA, h⟩ := hAll P hcap r F Q H hr hF hQ hH
    (fun i g hg => hz i g (hSub hg)) (fun i g hg => hq i g (hSub hg))
    (fun i g hg => hInc i g (hSub hg)) (fun i g hg => hEndpoint i g (hSub hg)) hFinite hLim
  exact ⟨δ, A, hδ, hδr.trans hrd, hA, h⟩

end TiltedIsing.Impl.Reference.Packet7R1
