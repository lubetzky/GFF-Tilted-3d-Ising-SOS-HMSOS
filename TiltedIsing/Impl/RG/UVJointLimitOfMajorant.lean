-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVJointReassembly
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Cutoff limits of positive-field power series on a common ball -/

public section

open Filter Topology
open scoped NNReal ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- A summable cutoff-uniform bound and coefficientwise convergence reassemble
the actual cutoff limit on the same ball. -/
theorem packet9UV_hasFPowerSeriesOnBall_limUnder_of_majorant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ≥0} (hR : 0 < R) (f : ℤ → E → ℂ)
    (p : ℤ → FormalMultilinearSeries ℂ E ℂ) (q : FormalMultilinearSeries ℂ E ℂ)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hSum : Summable fun n => B n * (R : ℝ)^n)
    (hBound : ∀ᶠ N in atTop, ∀ n, ‖p N n‖ ≤ B n)
    (hLim : ∀ n, Tendsto (fun N => p N n) atTop (𝓝 (q n)))
    (hRaw : ∀ᶠ N in atTop, HasFPowerSeriesOnBall (f N) (p N) 0 (R : ℝ≥0∞)) :
    HasFPowerSeriesOnBall (fun z => limUnder atTop (fun N => f N z)) q 0 (R : ℝ≥0∞) := by
  have hLimitNorm (n : ℕ) : ‖q n‖ ≤ B n :=
    le_of_tendsto (hLim n).norm (hBound.mono fun N hN => hN n)
  have hRadius : (R : ℝ≥0∞) ≤ q.radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm _
      (hSum.of_nonneg_of_le (fun n => by positivity) fun n =>
        mul_le_mul_of_nonneg_right (hLimitNorm n) (by positivity))
  refine ⟨hRadius, by exact_mod_cast hR, ?_⟩
  intro z hz
  rw [zero_add]
  have hDom (N : ℤ) (hb : ∀ n, ‖p N n‖ ≤ B n) (n : ℕ) :
      ‖p N n (fun _ => z)‖ ≤ B n * (R : ℝ)^n := by
    have hz' : ‖z‖ ≤ (R : ℝ) := by exact_mod_cast (mem_eball_zero_iff.mp hz).le
    refine ((p N n).le_opNorm _).trans ?_
    simp only [Fin.prod_const]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) (hB n)
  have ht (n : ℕ) : Tendsto (fun N => p N n (fun _ => z)) atTop
      (𝓝 (q n (fun _ => z))) :=
    (continuous_eval_const _).continuousAt.tendsto.comp (hLim n)
  have hc := tendsto_tsum_of_dominated_convergence hSum ht
    (hBound.mono hDom)
  have he := hRaw.mono fun N hN => by simpa only [zero_add] using (hN.hasSum hz).tsum_eq
  rw [(hc.congr' he).limUnder_eq]
  exact (q.summable_norm_apply (Metric.eball_subset_eball hRadius hz)).of_norm.hasSum

end TiltedIsing.Impl.RG.Weak51
