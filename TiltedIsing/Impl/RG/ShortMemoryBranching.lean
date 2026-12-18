-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryMarkedPaths
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! # Branching skeletons and endpoint activities

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Ordered rooted branching skeletons are represented by
the first-child/next-sibling binary encoding of the root's child forest.
The implicit root is an endpoint when the forest is empty. The carrier
excludes unary internal vertices, because those belong to the separately
summed scale chains. This module only handles skeletons and degree marks;
it does not assert the complete determinant/RG tree estimate.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Number of roots in a first-child/next-sibling forest. -/
@[expose] def shortMemoryForestRoots : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => 1 + shortMemoryForestRoots r

/-- Number of endpoint vertices in the encoded forest. A vertex is an
endpoint exactly when its first-child forest is empty. -/
@[expose] def shortMemoryForestEndpoints : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => (if l = .nil then 1 else 0) +
      shortMemoryForestEndpoints l + shortMemoryForestEndpoints r

/-- Every nonendpoint in the forest has at least two children. -/
@[expose] def ShortMemoryNoUnaryForest : BinaryTree Unit → Prop
  | .nil => True
  | .node _ l r => (l = .nil ∨ 2 ≤ shortMemoryForestRoots l) ∧
      ShortMemoryNoUnaryForest l ∧ ShortMemoryNoUnaryForest r

/-- Source branching skeleton: an implicit root and its child forest.
The empty forest is the single endpoint tree. -/
@[expose] def ShortMemoryBranchingSkeleton (t : BinaryTree Unit) : Prop :=
  (t = .nil ∨ 2 ≤ shortMemoryForestRoots t) ∧ ShortMemoryNoUnaryForest t

/-- Endpoint count of the full rooted skeleton, including the implicit
root when the tree consists of a single endpoint. -/
@[expose] def shortMemorySkeletonEndpoints (t : BinaryTree Unit) : ℕ :=
  if t = .nil then 1 else shortMemoryForestEndpoints t

/-- The number of vertices in a branching forest is paid by twice its
endpoint count, with one unit saved per forest root. -/
theorem shortMemory_forest_vertex_count (t : BinaryTree Unit)
    (ht : ShortMemoryNoUnaryForest t) :
    t.numNodes + shortMemoryForestRoots t ≤ 2 * shortMemoryForestEndpoints t := by
  induction t with
  | nil => simp [shortMemoryForestRoots, shortMemoryForestEndpoints]
  | node u l r ihl ihr =>
    obtain ⟨hl, hnl, hnr⟩ := ht
    have h₁ := ihl hnl
    have h₂ := ihr hnr
    by_cases he : l = .nil
    · subst l
      simp only [BinaryTree.numNodes, shortMemoryForestRoots, shortMemoryForestEndpoints,
        ite_true] at *
      omega
    · have hroots : 2 ≤ shortMemoryForestRoots l := hl.resolve_left he
      simp only [BinaryTree.numNodes, shortMemoryForestRoots, shortMemoryForestEndpoints,
        if_neg he]
      omega

/-- Each skeleton with `n` nonroot vertices has at least `n/2` endpoints.
Thus endpoint smallness pays the full branching-shape count. -/
theorem shortMemory_skeleton_vertex_count (t : BinaryTree Unit)
    (ht : ShortMemoryBranchingSkeleton t) :
    t.numNodes ≤ 2 * shortMemorySkeletonEndpoints t := by
  by_cases he : t = .nil
  · subst t; simp [shortMemorySkeletonEndpoints, BinaryTree.numNodes]
  · have h := shortMemory_forest_vertex_count t ht.2
    simp only [shortMemorySkeletonEndpoints, if_neg he]
    omega

/-- All source skeletons of a fixed number of nonroot vertices; finiteness
is derived from the Catalan enumeration of their actual binary encoding. -/
@[expose] noncomputable def shortMemorySkeletons (n : ℕ) : Finset (BinaryTree Unit) :=
  (BinaryTree.treesOfNumNodesEq n).filter ShortMemoryBranchingSkeleton

/-- An exponential bound on all branching shapes, independent of degree,
scale and spatial-range cutoffs. Ordered shapes overcount unordered ones.
-/
theorem shortMemory_skeleton_card (n : ℕ) :
    (shortMemorySkeletons n).card ≤ 4 ^ n := by
  apply (Finset.card_filter_le _ _).trans
  rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)

/-- The actual endpoint activity of any skeleton is bounded by one
square-root activity per nonroot vertex. -/
theorem shortMemory_skeleton_activity_le (t : BinaryTree Unit)
    (ht : ShortMemoryBranchingSkeleton t) (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ε ^ shortMemorySkeletonEndpoints t ≤ (Real.sqrt ε) ^ t.numNodes := by
  calc
    _ = (Real.sqrt ε) ^ (2 * shortMemorySkeletonEndpoints t) := by
      rw [pow_mul, Real.sq_sqrt hε]
    _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg ε)
      (Real.sqrt_le_one.mpr hε₁) (shortMemory_skeleton_vertex_count t ht)

/-- All branching skeletons, with any fixed polynomial number of marks,
are summable for sufficiently small endpoint activity. The sum uses the
actual shape-dependent number of endpoints, not a prescribed majorant.
-/
theorem shortMemory_branching_skeleton_summable (r : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : 4 * Real.sqrt ε < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ r *
      ∑ t ∈ shortMemorySkeletons n, ε ^ shortMemorySkeletonEndpoints t) := by
  have hε₁ : ε ≤ 1 := by
    have hs := Real.sq_sqrt hε
    have hn := Real.sqrt_nonneg ε
    nlinarith
  let a := 4 * Real.sqrt ε
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ha]; exact hsmall
  have hmajor : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ r * a ^ n) := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r ha₁
    have h₂ := h₁.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
      fun _ _ h => Nat.add_right_cancel h)
    by_cases hz : a = 0
    · rw [hz]
      apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      have hn0 : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
      simp [hn0]
    · have he (n : ℕ) : ((n : ℝ) + 1) ^ r * a ^ n =
          a⁻¹ * (((n + 1 : ℕ) : ℝ) ^ r * a ^ (n + 1)) := by
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp
      simpa only [he, Function.comp_def] using h₂.mul_left a⁻¹
  apply hmajor.of_nonneg_of_le (fun _ => by positivity)
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _t ∈ shortMemorySkeletons n, (Real.sqrt ε) ^ n := by
      apply Finset.sum_le_sum
      intro t ht
      have hmem := Finset.mem_filter.mp ht
      have hn := BinaryTree.mem_treesOfNumNodesEq.mp hmem.1
      simpa only [hn] using shortMemory_skeleton_activity_le t hmem.2 ε hε hε₁
    _ = (shortMemorySkeletons n).card * (Real.sqrt ε) ^ n := by simp
    _ ≤ (4 : ℝ) ^ n * (Real.sqrt ε) ^ n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast shortMemory_skeleton_card n) (by positivity)
    _ = a ^ n := by dsimp [a]; rw [mul_pow]

end TiltedIsing.Impl.RG
