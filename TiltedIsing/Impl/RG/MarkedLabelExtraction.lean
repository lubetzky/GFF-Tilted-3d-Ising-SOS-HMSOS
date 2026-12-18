-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedCollectionBudget

/-! # Extracting an exponential enhancement from labelled summands

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. These are finite nonnegative-sum lemmas, independent
of the geometric carrier. Physical applications must separately prove
the enhanced sum bound.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open scoped Classical

/-- Expanding a finite product and retaining each thin/fat label once, then
reindexing the three sums by their dependent-product carrier (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedSigmaExpansion {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (W : Finset α) (F : α → Finset (Finset γ)) (ct cf : γ → ℝ)
    (size : γ → ℕ) (A : ℝ) :
    (∑ w ∈ W, ∑ f ∈ F w, ∏ p ∈ f, (ct p * Real.exp (A * size p / 2) + cf p)) =
      ∑ j ∈ W.sigma (fun w => (F w).sigma (fun f => f.powerset)),
        Real.exp (A / 2 * ∑ p ∈ j.2.2, (size p : ℝ)) *
          ((∏ p ∈ j.2.2, ct p) * ∏ p ∈ j.2.1 \ j.2.2, cf p) := by
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  rw [markedEnhancedProduct_labels]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Split a nonnegative finite sum by its thin mass and extract the common enhancement
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedLabelExtraction {α : Type*} (S : Finset α) (w q : α → ℝ)
    (A δ m e : ℝ) (hA : 0 ≤ A) (hw : ∀ j ∈ S, 0 ≤ w j)
    (hq : ∀ j ∈ S, 0 ≤ q j)
    (hbudget : (∑ j ∈ S, Real.exp (A / 2 * q j) * w j) ≤ Real.exp (e * m)) :
    (∑ j ∈ S, w j) = (∑ j ∈ S with δ * m ≤ q j, w j) +
      (∑ j ∈ S with ¬ δ * m ≤ q j, w j) ∧
    0 ≤ (∑ j ∈ S with δ * m ≤ q j, w j) ∧
    0 ≤ (∑ j ∈ S with ¬ δ * m ≤ q j, w j) ∧
    (∑ j ∈ S with δ * m ≤ q j, w j) ≤ Real.exp ((e - A * δ / 2) * m) ∧
    (∑ j ∈ S with ¬ δ * m ≤ q j, w j) ≤ Real.exp (e * m) := by
  have hthin (j) (hj : j ∈ S.filter (fun j => δ * m ≤ q j)) :
      w j ≤ Real.exp (-A * δ * m / 2) * (Real.exp (A / 2 * q j) * w j) := by
    have he : 1 ≤ Real.exp (-A * δ * m / 2 + A / 2 * q j) := by
      apply Real.one_le_exp
      have hh := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2 hA
      nlinarith
    have hh := mul_le_mul_of_nonneg_right he (hw j (Finset.mem_filter.mp hj).1)
    rw [Real.exp_add] at hh
    simpa only [one_mul,mul_assoc] using hh
  have hsum : (∑ j ∈ S with δ * m ≤ q j, w j) ≤
      Real.exp (-A * δ * m / 2) * ∑ j ∈ S, Real.exp (A / 2 * q j) * w j := by
    apply (Finset.sum_le_sum hthin).trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro j hj _
    exact mul_nonneg (Real.exp_nonneg _) (hw j hj)
  have ht := hsum.trans (mul_le_mul_of_nonneg_left hbudget (Real.exp_nonneg (-A * δ * m / 2)))
  have hf : (∑ j ∈ S with ¬ δ * m ≤ q j, w j) ≤ Real.exp (e * m) := by
    apply le_trans _ hbudget
    apply (Finset.sum_le_sum (fun j hj => ?_)).trans
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj _
      exact mul_nonneg (Real.exp_nonneg _) (hw j hj)
    · have he := Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ A / 2)
        (hq j (Finset.mem_filter.mp hj).1))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (hw j (Finset.mem_filter.mp hj).1)
  refine ⟨(Finset.sum_filter_add_sum_filter_not S (fun j => δ * m ≤ q j) w).symm,
    Finset.sum_nonneg (fun j hj => hw j (Finset.mem_filter.mp hj).1),
    Finset.sum_nonneg (fun j hj => hw j (Finset.mem_filter.mp hj).1),?_,hf⟩
  apply ht.trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end TiltedIsing.Impl.RG
end
