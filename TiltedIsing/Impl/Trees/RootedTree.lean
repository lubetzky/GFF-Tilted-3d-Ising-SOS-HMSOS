-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Rooted marked tree summation

This file formalizes the rooted tree recursion and its anchored activity bound from
Lemma 5.11 [`lem:rooted-tree`].
-/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl

/-- The exponential weight `e^(u |S|)` in extended nonnegative reals. -/
noncomputable def rootedTreeExpWeight {V : Type*} (u : ℝ≥0∞) (S : Finset V) : ℝ≥0∞ :=
  EReal.exp (↑(u * S.card) : EReal)

/-- The contribution of one child attached at the parent mark `x`, when child heights are at most
`m`. The child support is summed over all finite supports containing the attachment point, and the
edge factor is summed over the possible child marks. -/
noncomputable def rootedTreeChildWeight {V : Type*} [Countable V]
    (k : V → V → ℝ≥0∞) (childSum : Finset V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ∑' y : V, k x y *
    (∑' S' : {S' : Finset V // y ∈ S'}, childSum S'.val)

/-- `treeSumHeight b k m S` is the exponential generating sum of rooted marked trees of height at
most `m` and root support `S`. Height zero consists only of the root activity. At the next height,
each child is attached by choosing a root mark, an edge endpoint, and a child support containing that
endpoint. The exponential of the single-child sum is exactly the sum over finite unordered
collections of children with the factors `1/j!` for `j` children, as in the first lines of the proof of
Lemma 5.11 [`lem:rooted-tree`]. -/
noncomputable def treeSumHeight {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (m : ℕ) (S : Finset V) : ℝ≥0∞ :=
  (Nat.rec (motive := fun _ => Finset V → ℝ≥0∞)
    (fun S => b S)
    (fun _ childSum S =>
      b S * EReal.exp (↑(∑ x ∈ S, rootedTreeChildWeight k childSum x) : EReal)) m) S

/-- The full rooted marked tree sum is the supremum of the sums with finite height cutoffs. -/
noncomputable def treeSum {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (S : Finset V) : ℝ≥0∞ :=
  ⨆ m : ℕ, treeSumHeight b k m S

private theorem rootedTree_childWeight_le {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x : V, ∑' y : V, k x y)
    (hb : ∀ x : V, (∑' S' : {S' : Finset V // x ∈ S'},
      b S'.val * rootedTreeExpWeight u S'.val) ≤ δ)
    (hGu : G * δ ≤ u)
    (m : ℕ)
    (hheight : ∀ S' : Finset V,
      treeSumHeight b k m S' ≤ b S' * rootedTreeExpWeight u S')
    (x : V) : rootedTreeChildWeight k (treeSumHeight b k m) x ≤ u := by
  classical
  have hchildren (y : V) :
      (∑' S' : {S' : Finset V // y ∈ S'}, treeSumHeight b k m S'.val) ≤ δ := by
    calc
      (∑' S' : {S' : Finset V // y ∈ S'}, treeSumHeight b k m S'.val) ≤
          ∑' S' : {S' : Finset V // y ∈ S'}, b S'.val * rootedTreeExpWeight u S'.val := by
        apply ENNReal.tsum_le_tsum
        intro S'
        exact hheight S'.val
      _ ≤ δ := hb y
  calc
    rootedTreeChildWeight k (treeSumHeight b k m) x ≤
        ∑' y : V, k x y * δ := by
      unfold rootedTreeChildWeight
      apply ENNReal.tsum_le_tsum
      intro y
      exact mul_le_mul_of_nonneg_left (hchildren y) (show 0 ≤ k x y from bot_le)
    _ = (∑' y : V, k x y) * δ := ENNReal.tsum_mul_right
    _ ≤ G * δ := by
      apply mul_le_mul_of_nonneg_right _ (show 0 ≤ δ from bot_le)
      rw [hG]
      exact le_iSup_of_le x le_rfl
    _ ≤ u := hGu

/-- Finite-height rooted tree summation bound from Lemma 5.11 [`lem:rooted-tree`]. -/
theorem rootedTree_bound_height {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x : V, ∑' y : V, k x y)
    (_hGfinite : G < ∞)
    (hb : ∀ x : V, (∑' S' : {S' : Finset V // x ∈ S'},
      b S'.val * rootedTreeExpWeight u S'.val) ≤ δ)
    (hGu : G * δ ≤ u) :
    ∀ m : ℕ, ∀ S : Finset V,
      treeSumHeight b k m S ≤ b S * rootedTreeExpWeight u S := by
  classical
  intro m
  induction m with
  | zero =>
      intro S
      change b S ≤ b S * EReal.exp (↑(u * S.card) : EReal)
      have harg : 0 ≤ (↑(u * S.card) : EReal) := by positivity
      have hexp : 1 ≤ EReal.exp (↑(u * S.card) : EReal) :=
        EReal.one_le_exp_iff.mpr harg
      calc
        b S = b S * 1 := (mul_one _).symm
        _ ≤ b S * EReal.exp (↑(u * S.card) : EReal) :=
          mul_le_mul_of_nonneg_left hexp (show 0 ≤ b S from bot_le)
  | succ m ih =>
      intro S
      change b S * EReal.exp
          (↑(∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k m) x) : EReal) ≤
        b S * rootedTreeExpWeight u S
      have hchild (x : V) (hx : x ∈ S) :
          rootedTreeChildWeight k (treeSumHeight b k m) x ≤ u :=
        rootedTree_childWeight_le b k G u δ hG hb hGu m ih x
      have hsum :
          (∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k m) x) ≤ u * S.card := by
        calc
          (∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k m) x) ≤
              ∑ x ∈ S, u := by
            apply Finset.sum_le_sum
            intro x hx
            exact hchild x hx
          _ = u * S.card := by simp [mul_comm]
      have hsumE :
          (↑(∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k m) x) : EReal) ≤
            (↑(u * S.card) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum
      have hexp := EReal.exp_monotone hsumE
      calc
        b S * EReal.exp
            (↑(∑ x ∈ S, rootedTreeChildWeight k (treeSumHeight b k m) x) : EReal) ≤
          b S * EReal.exp (↑(u * S.card) : EReal) :=
            mul_le_mul_of_nonneg_left hexp (show 0 ≤ b S from bot_le)

/-- The full rooted marked tree sum bound from Lemma 5.11 [`lem:rooted-tree`]. -/
theorem rootedTree_bound {V : Type*} [Countable V]
    (b : Finset V → ℝ≥0∞) (k : V → V → ℝ≥0∞) (G u δ : ℝ≥0∞)
    (hG : G = ⨆ x : V, ∑' y : V, k x y)
    (hGfinite : G < ∞)
    (hb : ∀ x : V, (∑' S' : {S' : Finset V // x ∈ S'},
      b S'.val * rootedTreeExpWeight u S'.val) ≤ δ)
    (hGu : G * δ ≤ u) (S : Finset V) :
    treeSum b k S ≤ b S * rootedTreeExpWeight u S := by
  unfold treeSum
  apply iSup_le
  intro m
  exact rootedTree_bound_height b k G u δ hG hGfinite hb hGu m S

end TiltedIsing.Impl
