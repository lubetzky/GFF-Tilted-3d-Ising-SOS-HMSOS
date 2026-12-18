-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowHistoryNorms
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic

/-! # Geometric tails for the critical recursion (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The bounded coordinates obtained by multiplying a decaying sequence by (2^{rj}). -/
abbrev CriticalBoundedSequence (E : Type*) [NormedAddCommGroup E] :=
  lp (fun _ : ℕ => E) ∞

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem criticalSequence_norm_apply (f : CriticalBoundedSequence E) (j : ℕ) :
    ‖f j‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f j

private theorem criticalTail_summable {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f : CriticalBoundedSequence E) (j : ℕ) :
    Summable (fun n : ℕ => c ^ n • f (j + n)) := by
  apply ((summable_geometric_of_lt_one hc hc').mul_right ‖f‖).of_norm_bounded
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc n)]
  exact mul_le_mul_of_nonneg_left (criticalSequence_norm_apply f _) (pow_nonneg hc n)

omit [CompleteSpace E] in
private theorem criticalTail_pointwise {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f : CriticalBoundedSequence E) (j : ℕ) :
    ‖∑' n : ℕ, c ^ n • f (j + n)‖ ≤ (1 - c)⁻¹ * ‖f‖ := by
  apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hc hc').mul_right ‖f‖)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc n)]
  exact mul_le_mul_of_nonneg_left (criticalSequence_norm_apply f _) (pow_nonneg hc n)

/-- Geometric backward summation in weighted coordinates. For the
quadratic relevant and marginal jets the ratios are (2^{-r}/2) and (2^{-r}). -/
@[expose] noncomputable def criticalGeometricTail {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f : CriticalBoundedSequence E) : CriticalBoundedSequence E :=
  ⟨fun j => ∑' n : ℕ, c ^ n • f (j + n),
    memℓp_infty ⟨(1 - c)⁻¹ * ‖f‖, by
      rintro _ ⟨j, rfl⟩
      exact criticalTail_pointwise hc hc' f j⟩⟩

omit [CompleteSpace E] in
theorem criticalGeometricTail_norm_le {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f : CriticalBoundedSequence E) :
    ‖criticalGeometricTail hc hc' f‖ ≤ (1 - c)⁻¹ * ‖f‖ :=
  lp.norm_le_of_forall_le' _ (criticalTail_pointwise hc hc' f)

theorem criticalGeometricTail_sub {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f g : CriticalBoundedSequence E) :
    criticalGeometricTail hc hc' (f - g) =
      criticalGeometricTail hc hc' f - criticalGeometricTail hc hc' g := by
  apply lp.ext
  funext j
  change (∑' n : ℕ, c ^ n • (f (j + n) - g (j + n))) =
    (∑' n : ℕ, c ^ n • f (j + n)) - (∑' n : ℕ, c ^ n • g (j + n))
  simp_rw [smul_sub]
  exact (criticalTail_summable hc hc' f j).tsum_sub (criticalTail_summable hc hc' g j)

/-- The backward sum solves the rescaled recurrence, with the first summand
giving the inhomogeneous term (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem criticalGeometricTail_step {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f : CriticalBoundedSequence E) (j : ℕ) :
    criticalGeometricTail hc hc' f j =
      f j + c • criticalGeometricTail hc hc' f (j + 1) := by
  change (∑' n : ℕ, c ^ n • f (j + n)) =
    f j + c • (∑' n : ℕ, c ^ n • f (j + 1 + n))
  rw [(criticalTail_summable hc hc' f j).tsum_eq_zero_add]
  simp only [pow_zero, Nat.add_zero, one_smul]
  congr 1
  rw [← (criticalTail_summable hc hc' f (j + 1)).tsum_const_smul c]
  congr 1
  funext n
  rw [pow_succ', mul_smul, show j + (n + 1) = j + 1 + n by omega]

/-- A solution in the weighted history space is uniquely determined by its
forcing. This enforces the zero terminal contribution at infinite scale. -/
theorem criticalGeometricTail_eq_of_step {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (f x : CriticalBoundedSequence E)
    (hx : ∀ j, x j = f j + c • x (j + 1)) :
    x = criticalGeometricTail hc hc' f := by
  let y := criticalGeometricTail hc hc' f
  have hstep (j : ℕ) : (x - y) j = c • (x - y) (j + 1) := by
    change x j - y j = c • (x (j + 1) - y (j + 1))
    rw [hx j, criticalGeometricTail_step hc hc' f j, smul_sub, add_sub_add_left_eq_sub]
  have hnorm : ‖x - y‖ ≤ c * ‖x - y‖ := by
    apply lp.norm_le_of_forall_le' _
    intro j
    rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (criticalSequence_norm_apply (x - y) _) hc
  have hzero : ‖x - y‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge hnorm) (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) hc')
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end TiltedIsing.Impl.RG
