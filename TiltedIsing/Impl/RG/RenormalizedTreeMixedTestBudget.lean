-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeComparisonInduction
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-!
# Mixed spatial test budgets for the coupled vertex induction

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The parameters below may be the product of ALL the
remaining child-position spaces. An iterated Fréchet derivative therefore
controls mixed child directions, including repeated directions. A
one-dimensional derivative estimate alone would not give this control.

These are raw test budgets, before distributional child evaluation. The
series result proves absolute convergence and the derivative/sum
interchange from summable bounds on the individual integrands. It does
not assume a bound on a contracted tree amplitude.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- A concrete finite-order test budget in all free spatial variables
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). The derivative is an operator norm, so this controls
every ordering and choice of mixed child directions. -/
structure RenormalizedMixedTestBudget {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (b : ℕ → ℝ) (F : E → ℂ) : Prop where
  smooth : ContDiff ℝ r F
  bound : ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ b k

/-- Evaluating the mixed derivative costs exactly the product of the
direction norms. In particular no conversion of a value bound into a
derivative bound is used. -/
theorem RenormalizedMixedTestBudget.apply_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {b : ℕ → ℝ} {F : E → ℂ}
    (hF : RenormalizedMixedTestBudget r b F)
    (k : ℕ) (hk : k ≤ r) (x : E) (v : Fin k → E) :
    ‖iteratedFDeriv ℝ k F x v‖ ≤ b k * ∏ i, ‖v i‖ := by
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hF.bound k hk x)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

/-- Scalar endpoint and normalization coefficients multiply every jet
budget by their modulus, without introducing derivative multiplicities. -/
theorem RenormalizedMixedTestBudget.const_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {b : ℕ → ℝ} {F : E → ℂ}
    (hF : RenormalizedMixedTestBudget r b F) (z : ℂ) :
    RenormalizedMixedTestBudget r (fun k => ‖z‖ * b k) (fun x => z * F x) := by
  refine ⟨hF.smooth.const_smul z, ?_⟩
  intro k hk x
  have h := iteratedFDeriv_const_smul_apply'
    ((hF.smooth.of_le (by exact_mod_cast hk)).contDiffAt) (a := z) (x := x)
  change ‖iteratedFDeriv ℝ k (fun x => z • F x) x‖ ≤ _
  rw [h, norm_smul]
  exact mul_le_mul_of_nonneg_left (hF.bound k hk x) (norm_nonneg _)

/-- The mixed derivative budget of a product is the full binomial
convolution. It retains all ways in which a Taylor insertion can hit
the shell cumulant or the external test (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem RenormalizedMixedTestBudget.mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {b c : ℕ → ℝ} {F G : E → ℂ}
    (hF : RenormalizedMixedTestBudget r b F)
    (hG : RenormalizedMixedTestBudget r c G)
    (hb : ∀ k ≤ r, 0 ≤ b k) :
    RenormalizedMixedTestBudget r
      (fun k => ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * b i * c (k - i)) (fun x => F x * G x) := by
  refine ⟨hF.smooth.mul hG.smooth, ?_⟩
  intro k hk x
  apply (norm_iteratedFDeriv_mul_le hF.smooth hG.smooth x (by exact_mod_cast hk)).trans
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ r := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
  have hki : k - i ≤ r := (Nat.sub_le _ _).trans hk
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hF.bound i hi' x) (by positivity))
    (hG.bound (k - i) hki x) (norm_nonneg _) (mul_nonneg (by positivity) (hb i hi'))

/-- Summable raw mixed-derivative budgets yield a smooth series, its
actual mixed derivatives term by term, and a budget on the result.
The conclusion includes absolute convergence of every derivative series;
thus the zero value convention for a divergent `tsum` is never used.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedMixedTestBudget_tsum {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (F : I → E → ℂ) (b : ℕ → I → ℝ)
    (hF : ∀ i, RenormalizedMixedTestBudget r (fun k => b k i) (F i))
    (hb : ∀ k ≤ r, Summable (b k)) :
    RenormalizedMixedTestBudget r (fun k => ∑' i, b k i) (fun x => ∑' i, F i x) ∧
    ∀ k ≤ r, ∀ x,
      Summable (fun i => ‖iteratedFDeriv ℝ k (F i) x‖) ∧
      iteratedFDeriv ℝ k (fun y => ∑' i, F i y) x =
        ∑' i, iteratedFDeriv ℝ k (F i) x := by
  have hs : ∀ k : ℕ, (k : ℕ∞) ≤ (r : ℕ∞) → Summable (b k) := by
    intro k hk
    exact hb k (by exact_mod_cast hk)
  have hm : ∀ (k : ℕ) i x, (k : ℕ∞) ≤ (r : ℕ∞) →
      ‖iteratedFDeriv ℝ k (F i) x‖ ≤ b k i := by
    intro k i x hk
    exact (hF i).bound k (by exact_mod_cast hk) x
  have he k (hk : k ≤ r) (x : E) :=
    iteratedFDeriv_tsum_apply (fun i => (hF i).smooth) hs hm
      (by exact_mod_cast hk : (k : ℕ∞) ≤ (r : ℕ∞)) x
  have ha k (hk : k ≤ r) (x : E) :
      Summable (fun i => ‖iteratedFDeriv ℝ k (F i) x‖) :=
    (hb k hk).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => (hF i).bound k hk x)
  refine ⟨⟨contDiff_tsum (fun i => (hF i).smooth) hs hm, ?_⟩,
    fun k hk x => ⟨ha k hk x, he k hk x⟩⟩
  intro k hk x
  rw [he k hk x]
  exact (norm_tsum_le_tsum_norm (ha k hk x)).trans
    ((ha k hk x).tsum_le_tsum (fun i => (hF i).bound k hk x) (hb k hk))

end TiltedIsing.Impl.RG
