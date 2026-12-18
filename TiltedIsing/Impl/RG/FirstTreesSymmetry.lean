-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Trees.RootedTree
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Exponential-series symmetry factors for independent children

See the proof of Lemma 5.11 [`lem:rooted-tree`]. Child choices may repeat and range over
an arbitrary carrier. Division by the number-of-children factorial is
retained explicitly; summing these ordered lists gives the exponential
used in the rooted marked-tree recursion.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Independent choices for an ordered list of `n` children. The identity
holds even if the nonnegative sum is infinite. -/
theorem firstTreeChildren_sum {A : Type*} (w : A → ℝ≥0∞) (n : ℕ) :
    (∑' f : Fin n → A, ∏ i, w (f i)) = (∑' a, w a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, pow_succ']

/-- The exponential formula in extended nonnegative reals, with a finite
single-child sum. No factorial or child-ordering count is dropped. -/
theorem firstTree_exponential_series (z : ℝ≥0∞) (hz : z ≠ ∞) :
    (∑' n : ℕ, z^n / (n.factorial : ℝ≥0∞)) = EReal.exp (z : EReal) := by
  rw [← EReal.coe_ennreal_toReal hz, EReal.exp_coe]
  have hs := NormedSpace.expSeries_div_hasSum_exp (z.toReal)
  rw [Real.exp_eq_exp_ℝ, ← hs.tsum_eq]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ)),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
  simp

/-- Summing finite ordered collections with the factors `1/n!` is exactly
the unordered-children exponential in the rooted recursion. -/
theorem firstTreeChildren_exponential {A : Type*} (w : A → ℝ≥0∞)
    (hw : (∑' a, w a) ≠ ∞) :
    (∑' n : ℕ, (∑' f : Fin n → A, ∏ i, w (f i))/(n.factorial : ℝ≥0∞)) =
      EReal.exp ((∑' a, w a : ℝ≥0∞) : EReal) := by
  simp_rw [firstTreeChildren_sum]
  exact firstTree_exponential_series _ hw

/-- A finite upper bound on the total single-child attachment cost bounds
the entire collection sum by its exponential. This is the precise local
symmetry-factor step used at each input of a rooted tree. -/
theorem firstTreeChildren_le_exp {A : Type*} (w : A → ℝ≥0∞) (v : ℝ≥0∞)
    (hv : v ≠ ∞) (hw : (∑' a, w a) ≤ v) :
    (∑' n : ℕ, (∑' f : Fin n → A, ∏ i, w (f i))/(n.factorial : ℝ≥0∞)) ≤
      EReal.exp (v : EReal) := by
  rw [firstTreeChildren_exponential w (ne_top_of_le_ne_top hv hw)]
  exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hw)

end TiltedIsing.Impl.RG
