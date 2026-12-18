-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Stabilization
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! # A uniform analytic fixed point near the free multiplier -/

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Real symmetry of limits taken in the complex coupling disc. -/
theorem im_eq_zero_of_tendsto {f : ℕ → ℂ} {z : ℂ}
    (hz : Tendsto f atTop (𝓝 z)) (h : ∀ᶠ n in atTop, (f n).im = 0) : z.im = 0 :=
  tendsto_nhds_unique
    ((Complex.continuous_im.tendsto z).comp hz) (tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm))

/-- Picard iteration proves the uniform implicit-function step, retaining
the radius and the bound linear in the coupling. Holomorphy follows from
uniform convergence on the common disc. -/
theorem analytic_fixedPoint_near_one {Φ : ℂ → ℂ → ℂ} {d u C : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hC : 0 ≤ C)
    (hsmall : C * d ≤ u)
    (hsize : ∀ g ∈ ball (0 : ℂ) d, ∀ z ∈ closedBall (1 : ℂ) u,
      ‖Φ g z - 1‖ ≤ C * ‖g‖)
    (hlip : ∀ g ∈ ball (0 : ℂ) d, ∀ z ∈ closedBall (1 : ℂ) u,
      ∀ w ∈ closedBall (1 : ℂ) u, ‖Φ g z - Φ g w‖ ≤ (1 / 2) * ‖z - w‖)
    (hhol : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 d) →
      (∀ g ∈ ball (0 : ℂ) d, f g ∈ closedBall (1 : ℂ) u) →
      DifferentiableOn ℂ (fun g => Φ g (f g)) (ball 0 d))
    (hreal : ∀ g : ℝ, (g : ℂ) ∈ ball (0 : ℂ) d →
      ∀ z ∈ closedBall (1 : ℂ) u, z.im = 0 → (Φ g z).im = 0) :
    ∃ ρ : ℂ → ℂ, AnalyticOnNhd ℂ ρ (ball 0 d) ∧
      (∀ g ∈ ball (0 : ℂ) d, ρ g ∈ closedBall (1 : ℂ) u ∧
        ρ g = Φ g (ρ g) ∧ ‖ρ g - 1‖ ≤ C * ‖g‖) ∧
      ∀ g : ℝ, (g : ℂ) ∈ ball (0 : ℂ) d → (ρ g).im = 0 := by
  let f (n : ℕ) (g : ℂ) := (Φ g)^[n] 1
  have hf₀ (g : ℂ) : f 0 g = 1 := rfl
  have hf_succ (n : ℕ) (g : ℂ) : f (n + 1) g = Φ g (f n g) := by
    simp [f, Function.iterate_succ_apply']
  have hmem (n : ℕ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) :
      f n g ∈ closedBall (1 : ℂ) u := by
    induction n with
    | zero => simpa [hf₀] using hu.le
    | succ n ih =>
      rw [hf_succ, mem_closedBall, dist_eq_norm]
      exact (hsize g hg _ ih).trans ((mul_le_mul_of_nonneg_left
        (mem_ball_zero_iff.mp hg).le hC).trans hsmall)
  have hdiff (n : ℕ) : DifferentiableOn ℂ (f n) (ball 0 d) := by
    induction n with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      rw [show f (n + 1) = fun g => Φ g (f n g) from funext (hf_succ n)]
      exact hhol (f n) ih (hmem n)
  have hstep (n : ℕ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) :
      ‖f (n + 1) g - f n g‖ ≤ C * ‖g‖ * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa only [hf_succ, hf₀, pow_zero, mul_one] using hsize g hg 1 (hmem 0 g hg)
    | succ n ih =>
      calc
        ‖f (n + 2) g - f (n + 1) g‖ =
            ‖Φ g (f (n + 1) g) - Φ g (f n g)‖ := by
          rw [hf_succ (n + 1), ← hf_succ n]
        _ ≤ (1 / 2) * ‖f (n + 1) g - f n g‖ :=
          hlip g hg _ (hmem (n + 1) g hg) _ (hmem n g hg)
        _ ≤ (1 / 2) * (C * ‖g‖ * (1 / 2) ^ n) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨ρ, hρ, ht⟩ := analytic_limit_of_increments hd hC
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hdiff hstep
  have hlimMem (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) : ρ g ∈ closedBall (1 : ℂ) u :=
    isClosed_closedBall.mem_of_tendsto (ht g hg).1
      (Eventually.of_forall fun n => hmem n g hg)
  refine ⟨ρ, hρ, fun g hg => ⟨hlimMem g hg, ?_, ?_⟩, ?_⟩
  · have hn : Tendsto (fun n => ‖f (n + 1) g - Φ g (ρ g)‖) atTop (𝓝 0) := by
      have hz : Tendsto (fun n => (1 / 2 : ℝ) * ‖f n g - ρ g‖) atTop (𝓝 0) := by
        simpa using ((ht g hg).1.sub_const (ρ g)).norm.const_mul (1 / 2 : ℝ)
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
      rw [hf_succ]
      exact hlip g hg _ (hmem n g hg) _ (hlimMem g hg)
    have hshift : Tendsto (fun n => f (n + 1) g) atTop (𝓝 (ρ g)) :=
      (ht g hg).1.comp (tendsto_add_atTop_nat 1)
    have he := tendsto_nhds_unique (hshift.sub_const (Φ g (ρ g))).norm hn
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  · refine le_of_tendsto (((ht g hg).1.sub_const (1 : ℂ)).norm) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hf_succ]
    exact hsize g hg _ (hmem n g hg)
  · intro g hg
    apply im_eq_zero_of_tendsto (ht g hg).1
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => simp [hf₀]
    | succ n ih =>
      rw [hf_succ]
      exact hreal g hg _ (hmem n g hg) ih

end TiltedIsing.Impl.Reference.Packet7R1
