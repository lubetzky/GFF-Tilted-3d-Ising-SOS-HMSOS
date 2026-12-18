-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-!
# Scalar resummation for the one-step kernel estimate
 These helpers turn the
datum-summed homogeneous estimates into a convergent quadratic series
and a convergent marked series. They do not assume a conclusion about
the full effective action or its derivative.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The `s = k + 2` coefficient, with the powers grouped to
display the small parameter `lam * N`. -/
@[expose] noncomputable def jetKernelOneStepMajorant (k : ℕ) (lam N : ℝ) : ℝ :=
  lam * N ^ 2 * (lam * N) ^ k * (1 / 2 : ℝ) ^ k /
    (((k : ℝ) + 2) * ((k : ℝ) + 1))

/-- The grouped coefficient is exactly the coefficient. -/
theorem jetKernelOneStepMajorant_eq (k : ℕ) (lam N : ℝ) :
    jetKernelOneStepMajorant k lam N =
      (4 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) * lam ^ (k + 1) *
        (1 / 2 : ℝ) ^ (k + 2) * N ^ (k + 2) := by
  simp only [jetKernelOneStepMajorant, pow_add, mul_pow]
  ring

/-- A geometric envelope for every homogeneous coefficient. -/
theorem jetKernelOneStepMajorant_le (k : ℕ) (lam N : ℝ)
    (hlam : 0 ≤ lam) (hN : 0 ≤ N) (hsmall : lam * N ≤ 1) :
    0 ≤ jetKernelOneStepMajorant k lam N ∧
      jetKernelOneStepMajorant k lam N ≤ lam * N ^ 2 * (1 / 2 : ℝ) ^ k := by
  have hp : (lam * N) ^ k ≤ 1 := pow_le_one₀ (mul_nonneg hlam hN) hsmall
  have hd : 1 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  constructor
  · unfold jetKernelOneStepMajorant
    positivity
  · calc
      _ ≤ lam * N ^ 2 * (lam * N) ^ k * (1 / 2 : ℝ) ^ k :=
        div_le_self (by positivity) hd
      _ ≤ lam * N ^ 2 * (1 / 2 : ℝ) ^ k := by
        have := mul_le_mul_of_nonneg_left hp
          (by positivity : 0 ≤ lam * N ^ 2 * (1 / 2 : ℝ) ^ k)
        nlinarith

/-- Resummation of homogeneous kernel values.

`F k` is the datum-summed term with `s = k + 2` inputs;
`hF` is its homogeneous norm estimate, with exactly the coefficient, by `jetKernelOneStepMajorant_eq`; `hsmall` is `lam N ≤ 1`.
The conclusions are absolute convergence and the bound `2 lam N²`.
This helper takes the homogeneous estimate as a dependency and is not
the source node asserting that estimate for contractions.
-/
theorem jetKernelOneStep_sum_bound_of_homogeneous_bounds
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : ℕ → E) (lam N : ℝ) (hlam : 0 ≤ lam) (hN : 0 ≤ N)
    (hsmall : lam * N ≤ 1)
    (hF : ∀ k, ‖F k‖ ≤ jetKernelOneStepMajorant k lam N) :
    Summable (fun k => ‖F k‖) ∧ Summable F ∧ ‖∑' k, F k‖ ≤ 2 * lam * N ^ 2 := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (lam * N ^ 2)
  have hpoint (k : ℕ) : ‖F k‖ ≤ lam * N ^ 2 * (1 / 2 : ℝ) ^ k :=
    (hF k).trans (jetKernelOneStepMajorant_le k lam N hlam hN hsmall).2
  have habs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨habs, habs.of_norm, ?_⟩
  calc
    _ ≤ ∑' k, ‖F k‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' k, lam * N ^ 2 * (1 / 2 : ℝ) ^ k := habs.tsum_le_tsum hpoint hg
    _ = 2 * lam * N ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)]
      ring

/-- The marked homogeneous coefficient, after marking any of its
`k + 2` input slots and replacing the marked norm by `M`. -/
@[expose] noncomputable def jetKernelOneStepMarkedMajorant
    (k : ℕ) (lam N M : ℝ) : ℝ :=
  lam * N * M * (lam * N) ^ k * (1 / 2 : ℝ) ^ k / ((k : ℝ) + 1)

/-- A geometric envelope for the marked coefficients. -/
theorem jetKernelOneStepMarkedMajorant_le (k : ℕ) (lam N M : ℝ)
    (hlam : 0 ≤ lam) (hN : 0 ≤ N) (hM : 0 ≤ M) (hsmall : lam * N ≤ 1) :
    jetKernelOneStepMarkedMajorant k lam N M ≤ lam * N * M * (1 / 2 : ℝ) ^ k := by
  have hp : (lam * N) ^ k ≤ 1 := pow_le_one₀ (mul_nonneg hlam hN) hsmall
  calc
    _ ≤ lam * N * M * (lam * N) ^ k * (1 / 2 : ℝ) ^ k :=
      div_le_self (by positivity) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    _ ≤ lam * N * M * (1 / 2 : ℝ) ^ k := by
      have := mul_le_mul_of_nonneg_left hp
        (by positivity : 0 ≤ lam * N * M * (1 / 2 : ℝ) ^ k)
      nlinarith

/-- Resummation of marked homogeneous values gives the differential
bound once the values are identified with the derivative.

`D k` is the sum over the `k + 2` possible marked input
slots; `M` is the marked direction's norm; the other hypotheses match
the preceding resummation statement. The conclusion is absolute convergence
and the stated `4 lam N M` bound. Differentiability and the identification
of `D` are separate obligations.
-/
theorem jetKernelOneStep_marked_sum_bound_of_homogeneous_bounds
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (D : ℕ → E) (lam N M : ℝ) (hlam : 0 ≤ lam) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hsmall : lam * N ≤ 1)
    (hD : ∀ k, ‖D k‖ ≤ jetKernelOneStepMarkedMajorant k lam N M) :
    Summable (fun k => ‖D k‖) ∧ Summable D ∧ ‖∑' k, D k‖ ≤ 4 * lam * N * M := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (lam * N * M)
  have hpoint (k : ℕ) : ‖D k‖ ≤ lam * N * M * (1 / 2 : ℝ) ^ k :=
    (hD k).trans (jetKernelOneStepMarkedMajorant_le k lam N M hlam hN hM hsmall)
  have habs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨habs, habs.of_norm, ?_⟩
  calc
    _ ≤ ∑' k, ‖D k‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' k, lam * N * M * (1 / 2 : ℝ) ^ k := habs.tsum_le_tsum hpoint hg
    _ = 2 * lam * N * M := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)]
      ring
    _ ≤ 4 * lam * N * M := by nlinarith [mul_nonneg (mul_nonneg hlam hN) hM]

end TiltedIsing.Impl.RG
