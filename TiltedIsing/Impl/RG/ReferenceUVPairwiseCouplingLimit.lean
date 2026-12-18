-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBareCouplingAnalytic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-! # Bare-coupling limits from pairwise cutoff estimates

The coefficient limit can be constructed after testing the measures.
This permits the quadratic scalar to use a distributional estimate
and the other sectors to use a variation estimate.
-/

public section

open Filter
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG

/-- Construct the cutoff limits of the individual series coefficients
from pairwise estimates and sum them on the common coupling disc. -/
theorem referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise
    (c : ℕ → ℕ → ℂ) (R : ℝ≥0) (hR : 0 < R)
    (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hc : ∀ N r, ‖c N r‖ * (R : ℝ)^r ≤ A)
    (hd : ∀ N N' r, N ≤ N' → ‖c N' r - c N r‖ * (R : ℝ)^r ≤ A * θ^N) :
    ∃ b : ℕ → ℂ,
      (∀ r, Tendsto (fun N => c N r) atTop (𝓝 (b r))) ∧
      let U := Metric.ball (0 : ℂ) R
      let F := fun N (g : ℂ) => ∑' r, c N r * g^r
      let f := fun g : ℂ => ∑' r, b r * g^r
      (∀ N, AnalyticOnNhd ℂ (F N) U) ∧ AnalyticOnNhd ℂ f U ∧
        TendstoLocallyUniformlyOn F f atTop U := by
  have hpos (r : ℕ) : 0 < (R : ℝ)^r := pow_pos hR r
  have hlimit (r : ℕ) : ∃ b, Tendsto (fun N => c N r) atTop (𝓝 b) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0' (fun N => A * θ^N / (R : ℝ)^r)
    · intro N N' h
      rw [dist_comm, dist_eq_norm, le_div_iff₀ (hpos r)]
      exact hd N N' r h
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul A).div_const
        ((R : ℝ)^r)
  choose b hb using hlimit
  refine ⟨b, hb, referenceUV_sourcePairing_analyticCutoffLimit_of_geometric c b R hR A θ
    hθ₀ hθ₁ hc ?_⟩
  intro N r
  rw [norm_sub_rev]
  have ht : Tendsto (fun N' => ‖c N' r - c N r‖ * (R : ℝ)^r)
      atTop (𝓝 (‖b r - c N r‖ * (R : ℝ)^r)) :=
    (((hb r).sub_const _).norm).mul_const _
  exact le_of_tendsto ht ((eventually_ge_atTop N).mono fun N' h => hd N N' r h)

end TiltedIsing.Impl.RG
