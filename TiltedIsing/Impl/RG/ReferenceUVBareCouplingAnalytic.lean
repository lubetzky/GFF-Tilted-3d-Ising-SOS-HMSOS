-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Scalar bare-coupling series on the cutoff disc

§5.7.3 [`sec:height-gaussianity`]. The fixed source tests are already
paired into the scalar coefficients. A common geometric bound in
coupling order, with a separate geometric gain in the cutoff,
gives holomorphy and locally uniform convergence on the same disc.
-/

public section

open Filter
open scoped Topology ENNReal NNReal

namespace TiltedIsing.Impl.RG

private theorem analyticOnNhd_tsum_pow_of_bound (c : ℕ → ℂ) (R : ℝ≥0) (hR : 0 < R)
    (A : ℝ) (hc : ∀ r, ‖c r‖ * (R : ℝ)^r ≤ A) :
    AnalyticOnNhd ℂ (fun g => ∑' r, c r * g^r) (Metric.ball 0 R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : (R : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound A
    intro r
    have hn : ‖p r‖ ≤ ‖c r‖ := by
      simp only [p, FormalMultilinearSeries.ofScalars, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        simp)
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans (hc r)
  have hpos : (0 : ℝ≥0∞) < R := by exact_mod_cast hR
  have ha := (p.hasFPowerSeriesOnBall (hpos.trans_le hp)).analyticOnNhd
  rw [show (fun g : ℂ => ∑' r, c r * g^r) = p.sum by
    funext g
    change _ = FormalMultilinearSeries.ofScalarsSum c g
    simpa only [smul_eq_mul] using (FormalMultilinearSeries.ofScalars_sum_eq c g).symm]
  intro g hg
  apply ha
  refine Metric.eball_subset_eball hp ?_
  simpa using hg

private theorem summable_norm_mul_pow_of_bound (c : ℕ → ℂ) {R ρ A : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hc : ∀ r, ‖c r‖ * R^r ≤ A) {g : ℂ} (hg : ‖g‖ ≤ ρ) :
    Summable (fun r => ‖c r * g^r‖) := by
  have hq₀ : 0 ≤ ρ/R := by positivity
  have hq₁ : ρ/R < 1 := (div_lt_one hR).mpr hρR
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun r => A * (ρ/R)^r) _ ((summable_geometric_of_lt_one hq₀ hq₁).mul_left A)
  intro r
  rw [norm_mul, norm_pow, div_pow]
  calc
    _ ≤ ‖c r‖ * ρ^r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg _) (norm_nonneg _)
    _ = (‖c r‖ * R^r) * (ρ^r / R^r) := by field_simp
    _ ≤ A * (ρ^r / R^r) := mul_le_mul_of_nonneg_right (hc r) (by positivity)

/-- Evaluating fixed source pairings as series in the bare coupling gives
analytic cutoff pairings and an analytic limit on the coupling disc.
The hypotheses are scalar versions of the uniform order bounds and
the cutoff comparison of item 4 of the reference bounds. -/
theorem referenceUV_sourcePairing_analyticCutoffLimit_of_geometric
    (c : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (R : ℝ≥0) (hR : 0 < R)
    (A θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hc : ∀ N r, ‖c N r‖ * (R : ℝ)^r ≤ A)
    (hd : ∀ N r, ‖c N r - b r‖ * (R : ℝ)^r ≤ A * θ^N) :
    let U := Metric.ball (0 : ℂ) R
    let F := fun N (g : ℂ) => ∑' r, c N r * g^r
    let f := fun g : ℂ => ∑' r, b r * g^r
    (∀ N, AnalyticOnNhd ℂ (F N) U) ∧ AnalyticOnNhd ℂ f U ∧
      TendstoLocallyUniformlyOn F f atTop U := by
  dsimp only
  have hRp : 0 < (R : ℝ) := hR
  have hb : ∀ r, ‖b r‖ * (R : ℝ)^r ≤ A + A := by
    intro r
    calc
      _ ≤ (‖c 0 r‖ + ‖c 0 r - b r‖) * (R : ℝ)^r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [sub_sub_cancel, norm_sub_rev] using (norm_sub_le (c 0 r) (c 0 r - b r))
      _ ≤ A + A := by
        rw [add_mul]
        exact add_le_add (hc 0 r) (by simpa using hd 0 r)
  refine ⟨fun N => analyticOnNhd_tsum_pow_of_bound _ R hR A (hc N),
    analyticOnNhd_tsum_pow_of_bound b R hR (A+A) hb, ?_⟩
  have hunif (ρ : ℝ) (hρ : 0 ≤ ρ) (hρR : ρ < R) :
      TendstoUniformlyOn (fun N (g : ℂ) => ∑' r, c N r * g^r)
        (fun g : ℂ => ∑' r, b r * g^r) atTop (Metric.closedBall 0 ρ) := by
    have hq₀ : 0 ≤ ρ / (R : ℝ) := by positivity
    have hq₁ : ρ / (R : ℝ) < 1 := (div_lt_one hRp).mpr hρR
    have hθ := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul A
    have hlim : Tendsto (fun N : ℕ => (A * θ^N) * (1 - ρ / (R : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hθ.mul_const ((1 - ρ / (R : ℝ))⁻¹)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_order.mp hlim).2 _ hε] with N hN g hg
    have hgn : ‖g‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero] using hg
    have hcS := (summable_norm_mul_pow_of_bound _ hRp hρ hρR (hc N) hgn).of_norm
    have hbS := (summable_norm_mul_pow_of_bound _ hRp hρ hρR hb hgn).of_norm
    have hdS := summable_norm_mul_pow_of_bound _ hRp hρ hρR (hd N) hgn
    rw [dist_comm, dist_eq_norm, ← hcS.tsum_sub hbS]
    simp_rw [← sub_mul]
    refine (norm_tsum_le_tsum_norm hdS).trans_lt ?_
    refine (hdS.tsum_le_tsum (fun r => ?_) ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (A * θ^N))).trans_lt ?_
    · rw [norm_mul, norm_pow, div_pow]
      calc
        _ ≤ ‖c N r - b r‖ * ρ^r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgn _) (norm_nonneg _)
        _ = (‖c N r - b r‖ * (R : ℝ)^r) * (ρ^r / (R : ℝ)^r) := by field_simp
        _ ≤ (A * θ^N) * (ρ^r / (R : ℝ)^r) := mul_le_mul_of_nonneg_right (hd N r) (by positivity)
    · rwa [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  rw [← show (⋃ ρ : {ρ : ℝ // 0 ≤ ρ ∧ ρ < R}, Metric.ball (0 : ℂ) ρ.1) = Metric.ball 0 R from by
    ext g
    simp only [Set.mem_iUnion, Metric.mem_ball, Subtype.exists]
    constructor
    · rintro ⟨ρ, ⟨_, hρ⟩, hg⟩
      exact hg.trans hρ
    · intro hg
      obtain ⟨ρ, hgρ, hρR⟩ := exists_between hg
      exact ⟨ρ, ⟨dist_nonneg.trans hgρ.le, hρR⟩, hgρ⟩]
  exact tendstoLocallyUniformlyOn_iUnion (fun _ => Metric.isOpen_ball)
    (fun ρ => (hunif ρ.1 ρ.2.1 ρ.2.2).tendstoLocallyUniformlyOn.mono Metric.ball_subset_closedBall)

end TiltedIsing.Impl.RG
