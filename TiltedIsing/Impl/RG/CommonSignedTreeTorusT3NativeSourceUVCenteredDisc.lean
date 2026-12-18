-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! # Control of the branch of a based ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Metric

/-- A uniform absolute disc bound on the site orders controls the
centered sum on a smaller disc. The estimate applies before the
connected orders are summed by using the Schwarz lemma on finite sums. -/
theorem physicalT3_nativeUV_centeredDisc_of_absoluteMass
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (order : ℕ → X → ℂ) {R B : ℝ} (hR : 0 < R)
    (hAnalytic : ∀ k, AnalyticOnNhd ℂ (order k) (ball 0 R))
    (hMass : ∀ X₀ : X, ‖X₀‖ ≤ R →
      Summable (fun k => ‖order k X₀‖) ∧ (∑' k, ‖order k X₀‖) ≤ B) :
    ∃ r > 0, r ≤ R ∧ ∀ X₀ : X, ‖X₀‖ ≤ r →
      ‖∑' k, (order k X₀ - order k 0)‖ < Real.pi := by
  have h₀ := hMass 0 (by simpa only [norm_zero] using hR.le)
  have hB := (tsum_nonneg fun k => norm_nonneg (order k 0)).trans h₀.2
  let r := R * min (1 / 2) (Real.pi / (4 * (B + 1)))
  have hr : 0 < r := mul_pos hR (lt_min (by norm_num) (by positivity))
  have hrR : r ≤ R / 2 := by
    unfold r
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le).trans_eq (by ring)
  refine ⟨r, hr, hrR.trans (by linarith), ?_⟩
  intro X₀ hX
  have hX' : X₀ ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hM := hMass X₀ (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hX'))
  let f (s : Finset ℕ) (x : X) := ∑ k ∈ s, (order k x - order k 0)
  have hs (s : Finset ℕ) (x : X) (hx : x ∈ ball 0 R) : ‖f s x‖ ≤ 2 * B := by
    have hxM := hMass x (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hx))
    have hsum₁ := (hxM.1.sum_le_tsum s (fun k _ => norm_nonneg _)).trans hxM.2
    have hsum₀ := (h₀.1.sum_le_tsum s (fun k _ => norm_nonneg _)).trans h₀.2
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => norm_sub_le _ _).trans
      (by rw [Finset.sum_add_distrib]; linarith))
  have hEst (s : Finset ℕ) : ‖f s X₀‖ ≤ (2 * B / R) * ‖X₀‖ := by
    have hf₀ : f s 0 = 0 := by simp [f]
    have hf : DifferentiableOn ℂ (f s) (ball 0 R) := by
      intro x hx
      exact (s.analyticAt_fun_sum (fun k _ => (hAnalytic k x hx).fun_sub (analyticAt_const (v := order k 0)))).differentiableAt.differentiableWithinAt
    have hmaps : Set.MapsTo (f s) (ball 0 R) (closedBall (f s 0) (2 * B)) := by
      intro x hx
      simpa only [mem_closedBall, hf₀, dist_zero_right] using hs s x hx
    simpa only [hf₀, dist_zero_right] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmaps hX'
  have hSum := (hM.1.of_norm.sub h₀.1.of_norm).hasSum
  have hBound : ‖∑' k, (order k X₀ - order k 0)‖ ≤ (2 * B / R) * ‖X₀‖ :=
    le_of_tendsto hSum.norm (Eventually.of_forall fun s => hEst s)
  refine hBound.trans_lt ?_
  have hXr : ‖X₀‖ ≤ R * (Real.pi / (4 * (B + 1))) :=
    hX.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le)
  calc
    (2 * B / R) * ‖X₀‖ ≤ (2 * B / R) * (R * (Real.pi / (4 * (B + 1)))) :=
      mul_le_mul_of_nonneg_left hXr (by positivity)
    _ = Real.pi * B / (2 * (B + 1)) := by field_simp; ring
    _ < Real.pi := by
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [mul_pos Real.pi_pos (show 0 < B + 2 by positivity)]

end TiltedIsing.Impl.RG.Packet3
