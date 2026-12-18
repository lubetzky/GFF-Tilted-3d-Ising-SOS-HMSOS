-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Degree reserves in the jet-kernel one-step estimate

These scalar estimates are independent of the carrier of kernels.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The binomial degree sum after whole-determinant Gram–Hadamard and
the tree/assignment bound. Each retained leg costs `a` and each
contracted leg costs `4 * τ`.

`f` is the complete input degree; `ha`, `hτ` are the
nonnegative retained/contracted leg costs; `hreserve` is exactly the
degree reserve. The conclusion sums all choices of retained
legs without a degree-dependent constant.
-/
theorem jetKernelOneStep_binomial_reserve (f : ℕ) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hreserve : a + 4 * τ ≤ 1) :
    (∑ e ∈ Finset.range (f + 1), (f.choose e : ℝ) *
      a ^ e * (4 * τ) ^ (f - e)) ≤ 1 := by
  have heq : (∑ e ∈ Finset.range (f + 1), (f.choose e : ℝ) *
      a ^ e * (4 * τ) ^ (f - e)) = (a + 4 * τ) ^ f := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using (add_pow a (4 * τ) f).symm
  rw [heq]
  exact pow_le_one₀ (by positivity) hreserve

/-- Paying for two distinguished contracted occurrences dominates the
unmarked binomial coefficient. -/
theorem jetKernelOneStep_choose_two (f c : ℕ) (hc : 2 ≤ c) :
    f.choose c ≤ f.choose 2 * (f - 2).choose (c - 2) := by
  have hpos : 1 ≤ c.choose 2 := Nat.one_le_iff_ne_zero.mpr
    (Nat.choose_pos hc).ne'
  calc
    f.choose c ≤ f.choose c * c.choose 2 := Nat.le_mul_of_pos_right _ hpos
    _ = f.choose 2 * (f - 2).choose (c - 2) := Nat.choose_mul hc

/-- The contracted binomial tail has a quadratic small factor.

`f + 2` is the complete degree, `c + 2` the number of
contracted legs. The sum includes all such choices (and hence also its
even subfamily). The right side pays two contracted legs and reserves
the remaining degree with `a + τ`.
-/
theorem jetKernelOneStep_self_contraction_reserve (f : ℕ) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    (∑ c ∈ Finset.range (f + 1), ((f + 2).choose (c + 2) : ℝ) *
      a ^ (f - c) * τ ^ (c + 2)) ≤
      ((f + 2).choose 2 : ℝ) * τ ^ 2 * (a + τ) ^ f := by
  calc
    _ ≤ ∑ c ∈ Finset.range (f + 1),
        ((f + 2).choose 2 : ℝ) * (f.choose c : ℝ) *
          a ^ (f - c) * τ ^ (c + 2) := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hτ _)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha _)
      exact_mod_cast jetKernelOneStep_choose_two (f + 2) (c + 2) (by omega)
    _ = ((f + 2).choose 2 : ℝ) * τ ^ 2 * (a + τ) ^ f := by
      rw [add_comm a τ, add_pow]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [pow_add]
      ring

/-- If the retained and contracted costs leave the `0.8` reserve, the
self-contraction coefficient is bounded by the defining sequence for
`C_s`. -/
theorem jetKernelOneStep_self_contraction_eight_tenths
    (f : ℕ) (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hreserve : a + τ ≤ (4 / 5 : ℝ)) :
    (∑ c ∈ Finset.range (f + 1), ((f + 2).choose (c + 2) : ℝ) *
      a ^ (f - c) * τ ^ (c + 2)) ≤
      ((f + 2).choose 2 : ℝ) * (4 / 5 : ℝ) ^ f * τ ^ 2 := by
  apply (jetKernelOneStep_self_contraction_reserve f a τ ha hτ).trans
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ a + τ) hreserve f
  nlinarith [mul_nonneg (Nat.cast_nonneg ((f + 2).choose 2) :
    (0 : ℝ) ≤ ((f + 2).choose 2 : ℝ)) (sq_nonneg τ)]

/-- The finite self-contraction reserve constant, with degrees shifted
by two to avoid natural subtraction in the defining supremum. -/
@[expose] noncomputable def jetKernelOneStepSelfConstant : ℝ :=
  ⨆ f : ℕ, ((f + 2).choose 2 : ℝ) * (4 / 5 : ℝ) ^ f

/-- The sequence defining the self-contraction constant is bounded. -/
theorem jetKernelOneStep_self_sequence_bound (f : ℕ) :
    ((f + 2).choose 2 : ℝ) * (4 / 5 : ℝ) ^ f ≤ 125 := by
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(4 / 5 : ℝ)‖ < 1)
  have h := hs.summable.le_tsum f (fun _ _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num at h ⊢
  exact h

/-- The supremum in `C_s` exists and dominates every complete degree. -/
theorem jetKernelOneStep_le_self_constant (f : ℕ) :
    ((f + 2).choose 2 : ℝ) * (4 / 5 : ℝ) ^ f ≤
      jetKernelOneStepSelfConstant := by
  unfold jetKernelOneStepSelfConstant
  apply le_ciSup ?_ f
  exact ⟨125, by rintro _ ⟨n, rfl⟩; exact jetKernelOneStep_self_sequence_bound n⟩

/-- The self-contraction binomial sum is at most `C_s * τ²`.

`a + τ ≤ 0.8` is the reserved leg budget obtained in the
standing small-history regime. `f + 2` is any complete degree, so the
constant is uniform in degree. The conclusion is the scalar part of
the contracted `s = 1` estimate, before its scale-change factor four.
-/
theorem jetKernelOneStep_self_contraction_constant_bound
    (f : ℕ) (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hreserve : a + τ ≤ (4 / 5 : ℝ)) :
    (∑ c ∈ Finset.range (f + 1), ((f + 2).choose (c + 2) : ℝ) *
      a ^ (f - c) * τ ^ (c + 2)) ≤ jetKernelOneStepSelfConstant * τ ^ 2 :=
  (jetKernelOneStep_self_contraction_eight_tenths f a τ ha hτ hreserve).trans
    (mul_le_mul_of_nonneg_right (jetKernelOneStep_le_self_constant f) (sq_nonneg τ))

/-- The standing normalization and degree-weight choices
supply the `0.8` reserve required by the self-contraction estimate.

`z` represents `|ζ|`; `hz` follows from
`|ζ - 1| ≤ ε ≤ 1/96`; `hτ` is the chosen `4τ ≤ 0.09` from the order of
constants. The conclusion supplies exactly the hypothesis used above.
-/
theorem jetKernelOneStep_history_self_reserve (z τ : ℝ)
    (hz : (95 / 96 : ℝ) ≤ z) (hτ : 4 * τ ≤ (9 / 100 : ℝ)) :
    1 / Real.sqrt (2 * z) + τ ≤ (4 / 5 : ℝ) := by
  have hs : (4 / 3 : ℝ) ≤ Real.sqrt (2 * z) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hpos : 0 < Real.sqrt (2 * z) := by linarith
  have hinv : 1 / Real.sqrt (2 * z) ≤ (3 / 4 : ℝ) :=
    (div_le_iff₀ hpos).mpr (by nlinarith)
  linarith

end TiltedIsing.Impl.RG
