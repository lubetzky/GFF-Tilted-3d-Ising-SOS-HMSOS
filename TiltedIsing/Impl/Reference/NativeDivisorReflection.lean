-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeField
import TiltedIsing.Impl.Reference.C3QuarticConjugateReadout
import TiltedIsing.Impl.Reference.C3QuarticConjugateShell
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Reality of the ordinary native divisors from kinetic volume limits -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Metric TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG
open scoped Topology

/-- Reflection propagates on the actual native potential through every depth
at which the second kinetic readout converges. This requires only the
kinetic limits, since those determine the ratios used to prepare the next
shell. -/
theorem nativeDivisor_im_eq_zero_of_kinetic_limits (D : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    ∃ γ > 0, ∀ (g : ℝ) (j : ℕ), ‖(g : ℂ) / (P.discriminant : ℂ)‖ < γ →
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      (∀ k ≤ j, ∃ Z : ℂ,
        Tendsto (fun L : ℝ => ((finiteLocalValues c L (V k L)).grad 1).2) atTop (𝓝 Z)) →
      (nativeDivisor D g j).im = 0 := by
  intro P c
  obtain ⟨γ, hγ, hUV⟩ := packet7C3NativeUVRestart_conjugateModes D
  have hc₂ : 0 < c / 2 := (packet7C3_selectedTopCarrier D).1
  have hc : 0 < c := by linarith
  let reflect (L : ℝ) (hL : 0 < L) := packet7C3ModeRelabel packet7C3ReflectEquiv
    (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
  have hLarge : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (c / 2) * L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / (c / 2))]
      with L hL hSide
    exact ⟨hL, by simpa only [mul_comm (c / 2) L] using (div_le_iff₀ hc₂).mp hSide⟩
  refine ⟨γ, hγ, ?_⟩
  intro g j hg V hKinetic
  let z (k : ℕ) := P.scalarRatio (limitLocalValues c (V k))
  have realRatio (k : ℕ) (hk : k ≤ j)
      (hReflect : ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c / 2) * L →
        packet7C3ConjugateModes (reflect L hL) (V k L) = V k L) :
      star (z k) = z k := by
    obtain ⟨Z, hZ⟩ := hKinetic k hk
    have hZReal : star Z = Z := by
      refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto Z).comp hZ) (hZ.congr' ?_)
      filter_upwards [hLarge] with L hL
      have h := packet7C3FiniteGradTwo_conjugateReflect hc hL.1 (V k L) 1
      change ((finiteLocalValues c L
        (packet7C3ConjugateModes (reflect L hL.1) (V k L))).grad 1).2 =
          star (((finiteLocalValues c L (V k L)).grad 1).2) at h
      rw [hReflect L hL.1 hL.2] at h
      exact h
    change star (-(limUnder atTop fun L : ℝ => ((finiteLocalValues c L (V k L)).grad 1).2) /
      (P.sqrtDisc : ℂ)) = _
    change _ = -(limUnder atTop fun L : ℝ => ((finiteLocalValues c L (V k L)).grad 1).2) /
      (P.sqrtDisc : ℂ)
    rw [hZ.limUnder_eq, star_div₀, star_neg, hZReal, Complex.star_def, Complex.conj_ofReal]
  have hReflect (k : ℕ) (hk : k ≤ j) :
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c / 2) * L →
        packet7C3ConjugateModes (reflect L hL) (V k L) = V k L := by
    induction k with
    | zero =>
      intro L hL hSide
      exact (hUV g L hg hL hSide).1
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      intro L hL hSide
      have h := packet7C3ConjugateModes_nativeShell_reflect P hc hL k (z k) (V k L)
      change packet7C3ConjugateModes (reflect L hL) (V (k + 1) L) =
        logNormalized (partialWick (P.shellCovariance c L k (star (z k)))
          (expTrunc (substitute (gmt20NativeShellInput P c L (star (z k))
            (packet7C3ConjugateModes (reflect L hL) (V k L)))))) at h
      rw [realRatio k hk' (ih hk'), ih hk' L hL hSide] at h
      exact h
  change ((1 : ℂ) + z j).im = 0
  rw [Complex.add_im, Complex.one_im, zero_add]
  exact Complex.conj_eq_iff_im.mp (realRatio j le_rfl (hReflect j le_rfl))

/-- If a native divisor is holomorphic on a given disc, kinetic volume
convergence on a real neighborhood of zero suffices for reality on its
whole real diameter. The reflection proof may use a radius depending on
the chart without shrinking the disc in the conclusion. -/
theorem nativeDivisor_im_eq_zero_on_disc_of_kinetic_limits
    (D : AdaptedInfraredCutoffData) (j : ℕ) {d : ℝ} (hd : 0 < d)
    (hDiff : DifferentiableOn ℂ (fun g => nativeDivisor D g j) (ball 0 d))
    (hLimits : ∀ᶠ g : ℝ in 𝓝 0, ∀ k ≤ j, ∃ Z : ℂ,
      Tendsto (fun L : ℝ => ((finiteLocalValues (packet7InitialRadius D) L
        (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian g k L)).grad 1).2) atTop (𝓝 Z)) :
    ∀ g : ℝ, |g| < d → (nativeDivisor D g j).im = 0 := by
  obtain ⟨γ, hγ, hReflect⟩ := nativeDivisor_im_eq_zero_of_kinetic_limits D
  let Δ := (packet7C3Parameters D).discriminant
  have hΔ : 0 < Δ := (packet7C3Parameters D).discriminant_pos
  have hGerm : (fun g : ℝ => (nativeDivisor D g j).im) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hLimits, ball_mem_nhds (0 : ℝ) (mul_pos hγ hΔ)] with g hKin hg
    apply hReflect g j _ hKin
    change ‖(g : ℂ) / (Δ : ℂ)‖ < γ
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hΔ.le,
      div_lt_iff₀ hΔ]
    exact mem_ball_zero_iff.mp hg
  have hAnalytic : AnalyticOnNhd ℝ (fun g : ℝ => (nativeDivisor D g j).im) (ball 0 d) := by
    intro g hg
    have hg' : (g : ℂ) ∈ ball 0 d := by
      rwa [mem_ball_zero_iff, Complex.norm_real, ← mem_ball_zero_iff]
    exact (Complex.imCLM.analyticAt _).comp
      (((hDiff.analyticOnNhd isOpen_ball) _ hg').restrictScalars.comp
        (Complex.ofRealCLM.analyticAt g))
  have hEq := hAnalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℝ) d).isPreconnected (mem_ball_self hd) hGerm
  intro g hg
  exact hEq (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hg))

end TiltedIsing.Impl.Reference.Packet7R1
