-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthMassSlices

import Mathlib.Tactic

/-! # Covariance-birth counting at the empty source allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The empty source allocation has no source weight or allocation loss.
The counted ordinary covariance births are proportional to the mass of
the tagged input provider and the covariance activity, including at zero. -/
theorem item5_ordinaryCovariance_series_le_of_massSlices
    {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s c₁ x q a : ℝ),
      0 < s → 0 ≤ c₁ → 0 ≤ x → x ≤ 1 → c₁ / cΓ * x ≤ 1 → 0 ≤ q → 0 ≤ a →
      ∀ (B : (r : ℕ) → Fin (r + 2) → (i : Fin (r + 2)) →
          (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal),
      (∀ r p i, (∑' n, ∑ l, B r p i n l) ≤ ENNReal.ofReal (if i = p then q else x)) →
      let u := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
      let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
      let lam := c₁ / cΓ
      (∑' r : ℕ, ∑' W : JetKernelOneStepColorDatum (r + 2), if r + 1 ≤ W.pairs then
        ENNReal.ofReal (a * ((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
          sineBranchWeight W u θ lam) *
          ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
            B r p i (W.degree i) l else 0
        else 0) ≤ ENNReal.ofReal (C * q * a) := by
  obtain ⟨C₀, hC₀, hcount⟩ := item5_covarianceBirth_countedSeries_of_massSlices hb hΓ hdegree
  let f (r : ℕ) := ((r : ℝ) + 2) * (1 / 2 : ℝ) ^ r
  have hf : Summable f := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := (1 / 2 : ℝ)) (by norm_num)
    have h₂ := (summable_nat_add_iff 2).mpr h₁
    have he (r : ℕ) : f r = 4 * (((r + 2 : ℕ) : ℝ) ^ 1 * (1 / 2 : ℝ) ^ (r + 2)) := by
      unfold f
      push_cast
      rw [pow_add]
      ring
    exact (h₂.mul_left 4).congr (fun r => (he r).symm)
  let H := ∑' r, f r
  have hH : 0 ≤ H := tsum_nonneg fun _ => by unfold f; positivity
  refine ⟨C₀ * (1 + H), by positivity, ?_⟩
  intro s c₁ x q a hs hc₁ hx hx₁ hsmall hq ha B hB u θ lam
  have hcount₀ := hcount [] s c₁ x 1 (ENNReal.ofReal q) (ENNReal.ofReal a)
    hs hc₁ hx hx₁ hsmall ENNReal.one_lt_top ENNReal.ofReal_lt_top (fun r _ => B r) (by
      intro r owner p i
      simpa only [subword, List.length_nil, List.ofFn_zero, List.filterMap_nil,
        ite_true, pow_zero, mul_one, apply_ite ENNReal.ofReal] using hB r p i)
  have hcount₁ : (∑' r : ℕ, ∑ p : Fin (r + 2),
      ∑' W : JetKernelOneStepColorDatum (r + 2), if r + 1 ≤ W.pairs then
        ENNReal.ofReal a * (ENNReal.ofReal
          (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W u θ lam) *
          ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
            B r p i (W.degree i) l else 0)
      else 0) ≤ ENNReal.ofReal q * ENNReal.ofReal a *
        (ENNReal.ofReal C₀ * ∑' r, ENNReal.ofReal (f r)) := by
    simpa only [List.length_nil, subword, List.ofFn_zero, List.filterMap_nil,
      Fintype.sum_unique, pow_zero, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, mul_one, Finset.prod_const_one, ENNReal.ofReal_one, f] using hcount₀
  refine le_trans ?_ (hcount₁.trans ?_)
  · apply ENNReal.tsum_le_tsum
    intro r
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply ENNReal.tsum_le_tsum
    intro W
    split_ifs
    · rw [Finset.mul_sum, mul_assoc a, ENNReal.ofReal_mul ha]
      exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)
    · simp
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold f; positivity) hf,
      ← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_mul hq]
    calc
      _ = ENNReal.ofReal (q * a * (C₀ * H)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hq ha)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h : C₀ * H ≤ C₀ * (1 + H) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC₀.le
        calc
          q * a * (C₀ * H) ≤ q * a * (C₀ * (1 + H)) :=
            mul_le_mul_of_nonneg_left h (mul_nonneg hq ha)
          _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
