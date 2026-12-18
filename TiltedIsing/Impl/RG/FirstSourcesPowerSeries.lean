-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Summing joint source power series

The Weierstrass interchange needed at Step 6 of the proof of Proposition 5.12 [`st:first-sources`], for an arbitrary
complex normed source space. In contrast to a slice criterion, this
retains an actual joint multilinear Taylor series.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology NNReal ENNReal
namespace TiltedIsing.Impl.RG

/-- Sum the multilinear Taylor coefficients before evaluation. -/
noncomputable def firstSourceSumPowerSeries {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ι → FormalMultilinearSeries ℂ E ℂ) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ∑' i, p i n

/-- Absolute summability of the joint coefficient envelope permits
both interchanges and supplies a genuine power series for the sum.
This helper carries a convergence premise; canonical node bounds must
discharge it in applications. -/
theorem firstSource_hasFPowerSeriesOnBall_tsum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (p : ι → FormalMultilinearSeries ℂ E ℂ)
    (x : E) (r : ℝ≥0) (hr : 0 < r)
    (hf : ∀ i, HasFPowerSeriesOnBall (f i) (p i) x r)
    (hs : Summable (fun j : ι × ℕ => ‖p j.1 j.2‖ * (r : ℝ)^j.2)) :
    HasFPowerSeriesOnBall (fun y => ∑' i, f i y) (firstSourceSumPowerSeries p) x r := by
  have hr' : 0 < (r : ℝ) := hr
  have hn (n : ℕ) : Summable (fun i => ‖p i n‖) := by
    have hh := (hs.prod_symm.prod_factor n).mul_right ((r : ℝ)^n)⁻¹
    simpa only [Prod.swap,mul_assoc,mul_inv_cancel₀ (pow_pos hr' n).ne',mul_one] using hh
  have hpn (n : ℕ) : Summable (fun i => p i n) := (hn n).of_norm
  have hbound (n : ℕ) : ‖firstSourceSumPowerSeries p n‖ * (r : ℝ)^n ≤
      ∑' i, ‖p i n‖ * (r : ℝ)^n := by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hn n)) (by positivity)
  refine ⟨FormalMultilinearSeries.le_radius_of_summable_norm _
    (hs.prod_symm.prod.of_nonneg_of_le (fun n => by positivity) hbound),by exact_mod_cast hr,?_⟩
  intro y hy
  have hyr : ‖y‖ ≤ (r : ℝ) := by
    have hh : (‖y‖₊ : ℝ≥0∞) < r := by
      simpa only [Metric.mem_eball,edist_zero_right,enorm] using hy
    exact_mod_cast hh.le
  have happly : Summable (fun j : ι × ℕ => ‖p j.1 j.2 (fun _ => y)‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    calc
      _ ≤ ‖p j.1 j.2‖ * ∏ _k : Fin j.2, ‖y‖ := (p j.1 j.2).le_opNorm _
      _ = ‖p j.1 j.2‖ * ‖y‖^j.2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyr _) (norm_nonneg _)
  have ha := happly.of_norm
  have heval (n : ℕ) : firstSourceSumPowerSeries p n (fun _ => y) =
      ∑' i, p i n (fun _ => y) :=
    ContinuousMultilinearMap.tsum_eval (hpn n) _
  have heq : (∑' n, ∑' i, p i n (fun _ => y)) = ∑' i, f i (x+y) := by
    rw [ha.tsum_comm]
    apply tsum_congr
    intro i
    exact (hf i).hasSum hy |>.tsum_eq
  have hh : HasSum (fun n => ∑' i, p i n (fun _ => y))
      (∑' n, ∑' i, p i n (fun _ => y)) := by
    simpa only [Prod.swap] using ha.prod_symm.prod.hasSum
  rw [heq] at hh
  simpa only [heval] using hh

end TiltedIsing.Impl.RG
