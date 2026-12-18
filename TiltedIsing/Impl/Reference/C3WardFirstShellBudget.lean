-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardShellMass
public import TiltedIsing.Impl.Reference.C3WardUVKineticVolume
public import TiltedIsing.Impl.Reference.C3WardShellContraction
public import TiltedIsing.Impl.Reference.C3WardShellVacuumCompensation
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Bounds for the dressed covariance at the actual first Ward shell -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- The actual plane kinetic ratio of the C.3 restart is analytic,
vanishes at zero, and stays in the closed half-ball on a smaller disc. -/
theorem packet7C3WardUVRestart_ratio_analytic_small_on_disc
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
    let z (g : ℂ) := P.scalarRatio (limitLocalValues c (V g))
    ∃ R > 0, z 0 = 0 ∧ AnalyticOnNhd ℂ z (ball 0 R) ∧
      ∀ g ∈ ball (0 : ℂ) R, ‖z g‖ ≤ 1/2 := by
  intro P c V z
  obtain ⟨R,hR,J,hJ₀,hJ,H⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_disc G
  let Z (g : ℂ) := -J g / (P.sqrtDisc : ℂ)
  have h₀ : Z 0 = 0 := by simp [Z, hJ₀]
  have hA : AnalyticOnNhd ℂ Z (ball 0 R) :=
    fun g hg => (hJ g hg).neg.div_const
  have hEq : Set.EqOn Z z (ball 0 R) := by
    intro g hg
    change -J g / (P.sqrtDisc : ℂ) =
      -(limUnder atTop (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2)) /
        (P.sqrtDisc : ℂ)
    rw [(H g hg).1.limUnder_eq]
  have hZ : ContinuousAt Z 0 := (hA 0 (mem_ball_self hR)).continuousAt
  have hNear : ball (0 : ℂ) (1/2) ∈ 𝓝 (Z 0) := by
    rw [h₀]
    exact ball_mem_nhds (0 : ℂ) (by norm_num)
  obtain ⟨r,hr,hrZ⟩ := Metric.mem_nhds_iff.mp (hZ.preimage_mem_nhds hNear)
  let U := ball (0 : ℂ) (min r R)
  have hUR : U ⊆ ball (0 : ℂ) R := ball_subset_ball (min_le_right _ _)
  have hEqU : Set.EqOn Z z U := fun g hg => hEq (hUR hg)
  refine ⟨min r R,lt_min hr hR, (hEq (mem_ball_self hR)).symm.trans h₀, ?_, ?_⟩
  · intro g hg
    apply (hA g (hUR hg)).congr
    filter_upwards [isOpen_ball.mem_nhds hg] with y hy
    exact hEqU hy
  · intro g hg
    rw [← hEqU hg]
    exact (mem_ball_zero_iff.mp (hrZ (ball_subset_ball (min_le_left _ _) hg))).le

/-- The scale-zero kinetic coefficient costs one power of the actual
bare coupling on a chart-specific complex disc. -/
theorem packet7C3WardUVRestart_ratio_linear_on_disc (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let z (g : ℂ) := P.scalarRatio (limitLocalValues c
      (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ g ∈ ball (0 : ℂ) R, ‖z g‖ ≤ C * ‖g‖ := by
  intro P c z
  obtain ⟨R,hR,h₀,hA,_⟩ := packet7C3WardUVRestart_ratio_analytic_small_on_disc G
  have hz₀ : z 0 = 0 := h₀
  have hD : HasDerivAt z (deriv z 0) 0 :=
    (hA 0 (mem_ball_self hR)).differentiableAt.hasDerivAt
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp hD.isBigO_sub
  have hNear : ∀ᶠ g in 𝓝 (0 : ℂ), ‖z g‖ ≤ max C 0 * ‖g‖ := by
    filter_upwards [hC] with g hg
    change ‖z g - z (0 : ℂ)‖ ≤ C * ‖g - (0 : ℂ)‖ at hg
    rw [hz₀,sub_zero,sub_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hNear
  exact ⟨r,max C 0,hr,le_max_right _ _,h⟩

/-- The selected first shell obeys the scale-adapted Haar line budget
on a chart-specific disc for the bare coupling. The covariance uses
the limiting kinetic ratio of the actual absorbed restart. -/
theorem packet7C3WardFirstShell_haarMass_on_disc
    (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let s := c/2
    let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
    let z (g : ℂ) := P.scalarRatio (limitLocalValues c (V g))
    ∃ R κ C : ℝ, 0 < R ∧ 0 < κ ∧ 0 < C ∧
      ∀ g ∈ ball (0 : ℂ) R, ∀ (L : ℝ) [Fact (0 < L)], 0 < L → ∀ (w : ℤˣ),
        (∫⁻ p : ReferenceUVSquareTorus L,
          ENNReal.ofReal (‖P.positionPropagator c L 0 (z g) w (referenceUV_squareCellLift L p)‖ *
            ((1+s*‖p‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖p‖))))) ≤
          ENNReal.ofReal (C / (s*P.sqrtDisc)) := by
  intro P c s V z
  obtain ⟨R,hR,_,_,H⟩ := packet7C3WardUVRestart_ratio_analytic_small_on_disc G
  obtain ⟨κ,C,hκ,hC,hMass⟩ := packet7C3_positionPropagator_haarMass_le
  have hc : 0 < c := by
    have hs := (packet7C3_selectedTopCarrier G).1
    change 0 < c/2 at hs
    linarith
  refine ⟨R,κ,C,hR,hκ,hC,?_⟩
  intro g hg L _ hL w
  simpa only [s, pow_zero, mul_one] using hMass G c hc L hL 0 (z g) (H g hg) w

end TiltedIsing.Impl.Reference
