-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Quartic increment bootstrap on the C.3 run

The numerical induction for §5.7.1 [`sec:sharp-source-flow`]. The ratio of
the two geometric rates accounts for the lag in the feedback term.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

private theorem geometricPartial_le {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (j : ℕ) :
    (∑ k ∈ Finset.range j, a ^ k) ≤ (1 - a)⁻¹ := by
  rw [← tsum_geometric_of_lt_one ha ha']
  exact (summable_geometric_of_lt_one ha ha').sum_le_tsum _ (fun k _ => pow_nonneg ha k)

/-- Small initial data remain in the working ball and all signed quartic
increments inherit the forcing rate. The recurrence only needs to hold
while the whole incoming prefix is in the working ball. -/
theorem packet7C3_quarticBootstrap_of_prefixIncrementInequality
    (q : ℕ → ℂ) {a b A C ε d : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 ≤ b) (hba : b < a) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hq₀ : ‖q 0‖ ≤ A * d)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * d ≤ ε)
    (hstep : ∀ j, (∀ k ≤ j, ‖q k‖ ≤ ε) →
      ‖q (j + 1) - q j‖ ≤ C * (d + ‖q j‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) * ‖q (k + 1) - q k‖) :
    ∀ j, ‖q j‖ ≤ ε ∧ ‖q (j + 1) - q j‖ ≤ 2 * C * (1 + ε * A) * d * a ^ j := by
  let M := 2 * C * (1 + ε * A) * d
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hratio₀ : 0 ≤ b / a := div_nonneg hb ha.le
  have hratio₁ : b / a < 1 := (div_lt_one ha).mpr hba
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let I k := ‖q (k + 1) - q k‖
    have hprev (k : ℕ) (hk : k ∈ Finset.range j) : I k ≤ M * a ^ k :=
      (ih k (Finset.mem_range.mp hk)).2
    have htotal : ‖q j‖ ≤ A * d + M * (1 - a)⁻¹ := by
      calc
        ‖q j‖ ≤ ‖q 0‖ + ∑ k ∈ Finset.range j, I k := by
          have h := norm_sum_le (Finset.range j) (fun k => q (k + 1) - q k)
          rw [Finset.sum_range_sub q] at h
          calc
            ‖q j‖ = ‖q 0 + (q j - q 0)‖ := by rw [add_sub_cancel]
            _ ≤ ‖q 0‖ + ‖q j - q 0‖ := norm_add_le _ _
            _ ≤ _ := add_le_add le_rfl h
        _ ≤ A * d + ∑ k ∈ Finset.range j, M * a ^ k :=
          add_le_add hq₀ (Finset.sum_le_sum hprev)
        _ ≤ A * d + M * (1 - a)⁻¹ := by
          rw [← Finset.mul_sum]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (geometricPartial_le ha.le ha' j) hM)
    have hguard : ‖q j‖ ≤ ε := htotal.trans (le_of_eq_of_le (by
      dsimp only [M]
      simp only [div_eq_mul_inv]
      ring) hsmall)
    have hsquare : ‖q j‖ ^ 2 ≤ ε * (A * d + M * (1 - a)⁻¹) := by
      rw [sq]
      exact mul_le_mul hguard htotal (norm_nonneg _) hε
    have hmemory : (∑ k ∈ Finset.range j, b ^ (j - k) * I k) ≤
        M * a ^ j * (1 - b / a)⁻¹ := by
      calc
        _ ≤ ∑ k ∈ Finset.range j, b ^ (j - k) * (M * a ^ k) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hprev k hk) (pow_nonneg hb _)
        _ = M * a ^ j * ∑ k ∈ Finset.range j, (b / a) ^ (j - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hjk : j - k + k = j := Nat.sub_add_cancel (Finset.mem_range.mp hk).le
          rw [← hjk, pow_add, div_pow]
          simp only [Nat.add_sub_cancel_right]
          field_simp [ha.ne']
        _ ≤ M * a ^ j * (1 - b / a)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsum := geometricPartial_le hratio₀ hratio₁ (j + 1)
          rw [← Finset.sum_range_reflect (fun k => (b / a) ^ k)] at hsum
          rw [Nat.add_sub_cancel] at hsum
          exact (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ j)) (fun k _ _ => pow_nonneg hratio₀ _)).trans hsum
    refine ⟨hguard, (hstep j (fun k hk =>
      (eq_or_lt_of_le hk).elim (fun h => h.symm ▸ hguard) (fun h => (ih k h).1))).trans ?_⟩
    calc
      _ ≤ C * (d + ε * (A * d + M * (1 - a)⁻¹)) * a ^ j +
          C * ε * (M * a ^ j * (1 - b / a)⁻¹) := by
        gcongr
      _ = (M / 2 + (C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹)) * M) * a ^ j := by
        dsimp only [M]
        ring
      _ ≤ (M / 2 + 1 / 2 * M) * a ^ j := by gcongr
      _ = M * a ^ j := by ring

/-- The same conclusion when the increment estimate needs only the current quartic guard. -/
theorem packet7C3_quarticBootstrap_of_incrementInequality
    (q : ℕ → ℂ) {a b A C ε d : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 ≤ b) (hba : b < a) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hq₀ : ‖q 0‖ ≤ A * d)
    (hfeedback : C * ε * ((1 - a)⁻¹ + (1 - b / a)⁻¹) ≤ 1 / 2)
    (hsmall : (A + 2 * C * (1 + ε * A) / (1 - a)) * d ≤ ε)
    (hstep : ∀ j, ‖q j‖ ≤ ε →
      ‖q (j + 1) - q j‖ ≤ C * (d + ‖q j‖ ^ 2) * a ^ j +
        C * ε * ∑ k ∈ Finset.range j, b ^ (j - k) * ‖q (k + 1) - q k‖) :
    ∀ j, ‖q j‖ ≤ ε ∧ ‖q (j + 1) - q j‖ ≤ 2 * C * (1 + ε * A) * d * a ^ j :=
  packet7C3_quarticBootstrap_of_prefixIncrementInequality q ha ha' hb hba hA hC hε hd hq₀
    hfeedback hsmall (fun j hj => hstep j (hj j le_rfl))

end TiltedIsing.Impl.Reference
