-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
public import TiltedIsing.Impl.RG.FirstTreesWindowCumulants
import Mathlib.Tactic

/-! # Separate root masses for the torus constant coefficient

The spatial root may be charged to an interaction support or to a free-source
edge. The other vertices use the uniform small activity bound (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The root at one site uses its own activity bound. All descendant
vertices use the uniform bound. -/
theorem torusFirstTrees_supportSeries_le_localRootMass {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (u : ℝ) (hu : 0 < u)
    (G δ δroot : ℝ≥0∞) (x : X)
    (hrow : ∀ y, (∑' z, k y z) ≤ G)
    (hb : ∀ y, (∑' S : {S : Finset X // y ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (hx : (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δroot) :
    firstTreeLabelledSupportSeries b k x ≤ δroot / (1 - 4 * (G * δ / ENNReal.ofReal u)) := by
  let B (i : ℕ) (s : Finset X) := if i = 0 ∧ x ∉ s then 0 else b s
  let d (i : ℕ) := if i = 0 then δroot else δ
  have hB (i : ℕ) (y : X) :
      (∑' S : {S : Finset X // y ∈ S},
        B i S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ d i := by
    by_cases hi : i = 0
    · subst i
      let f (S : Finset X) :=
        b S * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S
      change _ ≤ δroot
      apply le_trans _ hx
      rw [firstTreeRootedSum_indicator (fun S => B 0 S *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S) y,
        firstTreeRootedSum_indicator f x]
      apply ENNReal.tsum_le_tsum
      intro S
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> simp [B, f, hxS, hyS]
    · simpa [B, d, hi] using hb y
  have htree (r : ℕ)
      (tree : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees}) :
      (∑' S, firstTreeParentSupportTerm (firstTreeLabelledParent tree) b k x S) ≤
        δroot * (G * δ / ENNReal.ofReal u)^r *
          (firstTreeChildFactorials (firstTreeLabelledParent tree) : ℝ≥0∞) := by
    obtain ⟨R⟩ := firstTreeWick_exists_relabelling tree
    rw [firstTreeParentSupportSum_relabel _ R]
    have heq (S : Fin (r+1) → Finset X) :
        firstTreeIncreasingTerm r R.parent R.before (fun _ => b) k x S =
          firstTreeIncreasingTerm r R.parent R.before B k x S := by
      by_cases h : x ∈ S 0
      · unfold firstTreeIncreasingTerm
        simp only [h, ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i.val = 0
        · have hz : i = 0 := Fin.ext hi
          simp [B, hz, h]
        · simp [B, hi]
      · simp [firstTreeIncreasingTerm, h]
    simp_rw [heq]
    refine (firstTreeIncreasingSum_moment_bound r R.parent R.before B k
      (fun i m => (m.factorial : ℝ≥0∞) * d i / (ENNReal.ofReal u)^m) G hrow
      (fun i _ m y => firstTreeSupportMoment_div_bound (B i) u hu (d i) (hB i) y m) x).trans_eq ?_
    rw [← firstTreeRelabelling_childFactorials _ R, Nat.cast_prod]
    simp_rw [div_eq_mul_inv, ENNReal.inv_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, firstTreeIncreasingChildren_sum r R.parent R.before]
    have hd : (∏ i : Fin (r+1), d i.val) = δroot * δ^r := by
      rw [Fin.prod_univ_succ]
      simp [d]
    rw [hd, mul_pow, mul_pow]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  have horder (r : ℕ) :
      (∑' tree : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        ∑' S, firstTreeParentSupportTerm (firstTreeLabelledParent tree) b k x S) /
        (r.factorial : ℝ≥0∞) ≤ δroot * (4 * (G * δ / ENNReal.ofReal u))^r := by
    have hcount :
        (∑ tree : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          (firstTreeChildFactorials (firstTreeLabelledParent tree) : ℝ≥0∞)) ≤
          (r.factorial : ℝ≥0∞) * 4^r := by
      exact_mod_cast firstTreeWick_childFactorials_bound r
    let v := G * δ / ENNReal.ofReal u
    calc
      _ ≤ (∑' tree : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          δroot * v^r * (firstTreeChildFactorials (firstTreeLabelledParent tree) : ℝ≥0∞)) /
          (r.factorial : ℝ≥0∞) := ENNReal.div_le_div_right (ENNReal.tsum_le_tsum (htree r)) _
      _ ≤ (δroot * v^r * ((r.factorial : ℝ≥0∞) * 4^r)) / (r.factorial : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left, tsum_fintype]
        exact ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hcount bot_le) _
      _ = _ := by
        rw [div_eq_mul_inv, mul_pow]
        change _ = δroot * (4^r * v^r)
        calc
          _ = (δroot * (4^r * v^r)) *
              ((r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp), mul_one]
  unfold firstTreeLabelledSupportSeries
  apply (ENNReal.tsum_le_tsum horder).trans_eq
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]
  rfl

/-- Summing the local root bounds charges the two root masses separately.
On the torus one can take the interaction mass to be proportional to the
number of sites and the free-source mass to be proportional to the number
of source edges. The same geometric denominator pays all descendants. -/
theorem torusFirstTrees_windowSeries_le_separateRootMasses {P X : Type*} [Fintype X]
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (hS : ∀ p, (support p).Nonempty) (u : ℝ) (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (interaction source : X → ℝ≥0∞) (I J : ℝ≥0∞)
    (hroot : ∀ x, let mass := ∑' p, (if x ∈ support p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p) else 0)
      mass ≤ δ ∧ mass ≤ interaction x + source x)
    (hI : ∑ x, interaction x ≤ I) (hJ : ∑ x, source x ≤ J) :
    firstTreeWindowPatternSeries support activity k ≤
      (I + J) / (1 - 4 * (G * δ / ENNReal.ofReal u)) := by
  refine (firstTreeWindowPatternSeries_le_roots support activity k Finset.univ
    (fun p => ⟨hS p, Finset.subset_univ _⟩)).trans ?_
  calc
    _ ≤ ∑ x, (interaction x + source x) / (1 - 4 * (G * δ / ENNReal.ofReal u)) := by
      apply Finset.sum_le_sum
      intro x _
      rw [firstTreePatternSeries_eq_supportSeries]
      apply torusFirstTrees_supportSeries_le_localRootMass _ _ u hu G δ _ x hrow
      · intro y
        rw [firstTreeSupportActivity_rooted_sum]
        exact (hroot y).1
      · rw [firstTreeSupportActivity_rooted_sum]
        exact (hroot x).2
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add hI hJ) bot_le

/-- Sum absolute constant cumulant coefficients using their actual logarithmic
factorial. The rooted positive series has the smaller factorial and so pays
the full constant sum without an extra order-dependent loss. -/
theorem torusFirstTrees_absoluteConstantSeries_le_of_tupleBound
    {P X : Type*} (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : X → X → ℝ≥0∞)
    (coefficient : FirstTreeInputTupleIndex P → ℂ)
    (hfinite : ∀ (r : ℕ) (p : Fin (r+1) → P),
      ENNReal.ofReal ‖coefficient ⟨r, p⟩‖ ≤ firstTreePatternTupleWeight support activity k p) :
    (∑' i : FirstTreeInputTupleIndex P,
      ENNReal.ofReal ‖coefficient i / ((i.1+1).factorial : ℂ)‖) ≤
      firstTreeWindowPatternSeries support activity k := by
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → P,
        firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro r
      apply ENNReal.tsum_le_tsum
      intro p
      rw [norm_div, Complex.norm_natCast,
        ENNReal.ofReal_div_of_pos (show (0 : ℝ) < (r+1).factorial by positivity),
        ENNReal.ofReal_natCast]
      apply (ENNReal.div_le_div_right (hfinite r p) _).trans
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.inv_le_inv.mpr
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    _ = _ := by
      unfold firstTreeWindowPatternSeries firstTreePatternTupleWeight
      apply tsum_congr
      intro r
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      congr 1
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), tsum_fintype]

end TiltedIsing.Impl.RG
