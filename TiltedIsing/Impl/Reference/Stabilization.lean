-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Geometric
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Stabilization of the fixed-lag kernels on a common complex disc -/

public section

open Filter Finset Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Geometrically small changes give a holomorphic limit on the same disc.
The tail constant can still be proportional to the coupling at each point. -/
theorem analytic_limit_of_increments {f : ℕ → ℂ → ℂ} {d r A : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hf : ∀ j, DifferentiableOn ℂ (f j) (ball 0 d))
    (hstep : ∀ j g, g ∈ ball (0 : ℂ) d → ‖f (j + 1) g - f j g‖ ≤ A * ‖g‖ * r ^ j) :
    ∃ limit : ℂ → ℂ, AnalyticOnNhd ℂ limit (ball 0 d) ∧
      ∀ g ∈ ball (0 : ℂ) d, Tendsto (fun j => f j g) atTop (𝓝 (limit g)) ∧
        ∀ j, ‖f j g - limit g‖ ≤ A * ‖g‖ * r ^ j / (1 - r) := by
  classical
  have h (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) :
      ∃ b, Tendsto (fun j => f j g) atTop (𝓝 b) ∧
        ∀ j, ‖f j g - b‖ ≤ A * ‖g‖ * r ^ j / (1 - r) := by
    simpa only [dist_eq_norm] using exists_limit_of_increments (fun j => f j g) hr₁
      (fun j => by
        rw [dist_comm, dist_eq_norm]
        exact hstep j g hg)
  let limit (g : ℂ) := if hg : g ∈ ball (0 : ℂ) d then (h g hg).choose else 0
  have hlim (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) :
      Tendsto (fun j => f j g) atTop (𝓝 (limit g)) ∧
        ∀ j, ‖f j g - limit g‖ ≤ A * ‖g‖ * r ^ j / (1 - r) := by
    simpa only [limit, dif_pos hg] using (h g hg).choose_spec
  have hb : Tendsto (fun j : ℕ => A * d * r ^ j / (1 - r)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁
    simpa using ((tendsto_const_nhds (x := A * d)).mul hp).div_const (1 - r)
  have hunif : TendstoUniformlyOn f limit atTop (ball 0 d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with j hj g hg
    rw [dist_comm, dist_eq_norm]
    refine ((hlim g hg).2 j).trans_lt ?_
    exact lt_of_le_of_lt (by
      have hgd : ‖g‖ ≤ d := (mem_ball_zero_iff.mp hg).le
      gcongr) hj
  have hdiff := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hf) isOpen_ball
  exact ⟨limit, hdiff.analyticOnNhd isOpen_ball, hlim⟩

/-- Stabilize only the physical entries `l ≤ j`. The extension used
while taking the limit holds the first value at lag `l` fixed for `j < l`. -/
theorem fixedLag_limits {K : ℕ → ℕ → ℂ → ℂ} {d A r s t : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hhol : ∀ j l, l ≤ j → DifferentiableOn ℂ (K j l) (ball 0 d))
    (hsize : ∀ j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d, ‖K j l g‖ ≤ A * ‖g‖ * s ^ l)
    (hshift : ∀ j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K (j + 1) l g - K j l g‖ ≤ A * ‖g‖ * t ^ l * r ^ j) :
    ∃ m : ℕ → ℂ → ℂ,
      (∀ l, AnalyticOnNhd ℂ (m l) (ball 0 d)) ∧
      ∀ g ∈ ball (0 : ℂ) d, ∀ l,
        Tendsto (fun j => K j l g) atTop (𝓝 (m l g)) ∧
        ‖m l g‖ ≤ A * ‖g‖ * s ^ l ∧ ∀ j, l ≤ j →
          ‖K j l g - m l g‖ ≤ (A * t ^ l) * ‖g‖ * r ^ j / (1 - r) := by
  classical
  have h (l : ℕ) := analytic_limit_of_increments (f := fun j => K (max j l) l)
    hd (A := A * t ^ l) (mul_nonneg hA (pow_nonneg ht _)) hr hr₁
    (fun j => hhol _ _ (le_max_right j l)) (fun j g hg => by
      by_cases hl : l ≤ j
      · rw [max_eq_left hl, max_eq_left (hl.trans (Nat.le_succ j))]
        convert hshift j l hl g hg using 1 <;> ring
      · have hj : j + 1 ≤ l := by omega
        rw [max_eq_right (by omega : j ≤ l), max_eq_right hj, sub_self, norm_zero]
        positivity)
  choose m hm hlim using h
  refine ⟨m, hm, fun g hg l => ⟨?_, ?_, ?_⟩⟩
  · apply (hlim l g hg).1.congr'
    filter_upwards [eventually_ge_atTop l] with j hj
    rw [max_eq_left hj]
  · apply le_of_tendsto ((hlim l g hg).1.norm)
    exact Eventually.of_forall (fun j => hsize _ _ (le_max_right j l) g hg)
  · intro j hj
    simpa only [max_eq_left hj] using (hlim l g hg).2 j

/-- The compound path reserve: after spending `1/8` on the source path,
the forcing at shell `h` retains `5/8` decay to the receiving shell.
This convolution preserves the half-rate. -/
theorem marked_convolution_le (j : ℕ) :
    decay (5 / 8) ^ j +
      ∑ h ∈ range (j + 1), decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h ≤
    (1 + 1 / (1 - decay (1 / 8))) * decay (1 / 2) ^ j := by
  have hr := decay_pos (1 / 2)
  have hs := decay_pos (5 / 8)
  have hratio : decay (5 / 8) / decay (1 / 2) = decay (1 / 8) := by
    rw [decay_div]
    norm_num
  have hsr : decay (5 / 8) < decay (1 / 2) :=
    (div_lt_one hr).mp (hratio ▸ decay_lt_one (by norm_num : (0 : ℝ) < 1 / 8))
  calc
    _ ≤ decay (1 / 2) ^ j + decay (1 / 2) ^ j / (1 - decay (5 / 8) / decay (1 / 2)) :=
      add_le_add (pow_le_pow_left₀ hs.le hsr.le _) (geometric_convolution_le hr hs.le hsr _)
    _ = _ := by rw [hratio]; ring

end TiltedIsing.Impl.Reference.Packet7R1
