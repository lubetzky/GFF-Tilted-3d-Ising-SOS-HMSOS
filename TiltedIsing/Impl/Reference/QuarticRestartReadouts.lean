-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPlaneDerivative
public import TiltedIsing.Impl.Reference.C3QuarticRealSlice
import TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy

/-! # Ordinary readouts in the C.3 quartic restart -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The finite-period holomorphy step preserves one coupling disc.
Each depth can have its own period threshold. -/
theorem packet7C3NativeReadouts_analyticOnNhd_of_prefixGuards
    (G : AdaptedInfraredCutoffData) (R : ℝ) :
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let V (j : ℕ) (g : ℂ) := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
    let z (j : ℕ) (g : ℂ) := P.scalarRatio (limitLocalValues c (V j g))
    (∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => l (V 0 g L)) (ball 0 R)) →
    (∀ j, AnalyticOnNhd ℂ (z j) (ball 0 R)) →
    (∀ j g, g ∈ ball (0 : ℂ) R → 1 + z j g ≠ 0 ∧
      ∀ q : ℝ × ℝ, 1 + z j g * (P.irCutoff c j q : ℂ) ≠ 0) →
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) R,
      scalarPart (partialWick (P.shellCovariance c L j (z j g))
        (expTrunc (substitute (gmt20NativeShellInput P c L (z j g) (V j g L))))) ≠ 0) →
    ∀ j, ∀ᶠ L : ℝ in atTop, ∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => l (V j g L)) (ball 0 R) := by
  intro c P V z hSeed hz hDiv hVac j
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    filter_upwards [ih, hVac j] with L hV hVacL
    intro l g hg
    exact packet7C3Shell_readout_analyticAt_of_guards P c L j
      (fun read => hV read g hg) (hz j g hg)
      (hDiv j g hg).1 (hDiv j g hg).2 (hVacL g hg) l

/-- Locally uniform limits of the raw quartic readout and convergence of
the kinetic readout give the three analytic clauses on the same disc. -/
theorem packet7C3ComplexQuartic_analytic_unit_real_of_readoutLimits
    (G : AdaptedInfraredCutoffData) {R : ℝ} (hR : 0 < R) :
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let V (j : ℕ) (g : ℂ) := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
    let z (j : ℕ) (g : ℂ) := P.scalarRatio (limitLocalValues c (V j g))
    (∀ j, AnalyticOnNhd ℂ (z j) (ball 0 R)) →
    (∀ j g, g ∈ ball (0 : ℂ) R → 1 + z j g ≠ 0) →
    (∀ j, ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ
      (fun g => quarticKernel c L (V j g L)) (ball 0 R)) →
    (∀ j, ∃ Q, TendstoLocallyUniformlyOn
      (fun (L : ℝ) g => quarticKernel c L (V j g L)) Q atTop (ball 0 R)) →
    (∀ j (g : ℝ), |g| < R → ∃ Z : ℂ,
      Tendsto (fun L : ℝ => ((finiteLocalValues c L (V j g L)).grad 1).2) atTop (𝓝 Z)) →
    ∀ j, AnalyticOnNhd ℂ (packet7C3ComplexQuartic G j) (ball 0 R) ∧
      HasDerivAt (packet7C3ComplexQuartic G j) 1 0 ∧
      ∀ g : ℝ, |g| < R → (packet7C3Quartic G g j).im = 0 := by
  intro c P V z hz hDiv hDiff hLimit hKin j
  obtain ⟨Q, hQ⟩ := hLimit j
  obtain ⟨hA, hD⟩ := packet7C3ComplexQuartic_analytic_hasDerivAt_of_planeReadouts G j hR Q
    ⟨fun k _ => hz k, hDiv j, hDiff j, hQ⟩
  refine ⟨hA, hD, packet7C3Quartic_real_on_disc_of_real_germ G j hR hA ?_⟩
  obtain ⟨γ, hγ, hReal⟩ := packet7C3NativeQuartic_real_of_volumeLimits G
  have hΔ : 0 < P.discriminant := P.discriminant_pos
  filter_upwards [ball_mem_nhds (0 : ℝ) (lt_min hR (mul_pos hγ hΔ))] with g hg
  have hsmall : |g| < min R (γ * P.discriminant) := by
    simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using hg
  have hgR := hsmall.trans_le (min_le_left _ _)
  have hgγ : ‖(g : ℂ) / (P.discriminant : ℂ)‖ < γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_of_nonneg hΔ.le,
      div_lt_iff₀ hΔ, Real.norm_eq_abs]
    exact hsmall.trans_le (min_le_right _ _)
  have hgC : (g : ℂ) ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hgR
  exact hReal g j hgγ (fun k _ => hKin k g hgR) ⟨Q g, hQ.tendsto_at hgC⟩

end TiltedIsing.Impl.Reference
