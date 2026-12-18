-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesLeafSum
import Mathlib.Tactic

/-! # Leaf elimination for globally labelled support trees

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A topological labelling puts every parent before its
children. The summand below is the actual product of node activities
and support endpoint sums. It has one rooted support constraint, and
retains every support assignment, rather than defining the partition
sum by the rooted-tree recursion.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Nonnegative support term for a tree whose parent labels precede
their children. Label zero is rooted at the prescribed site. -/
@[expose] noncomputable def firstTreeIncreasingTerm {X : Type*}
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (x : X) (S : Fin (r+1) → Finset X) : ℝ≥0∞ :=
  (if x ∈ S 0 then ∏ i, b i.val (S i) else 0) *
    ∏ j : Fin r, firstTreeSupportEdge k
      (S ⟨p j.val, by have := hp j.val j.isLt; omega⟩) (S j.succ)

/-- The last label is a genuine leaf. Its only support dependence is
its activity and the edge to its parent. -/
theorem firstTreeIncreasingTerm_snoc {X : Type*}
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r+1, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (x : X) (S : Fin (r+1) → Finset X) (T : Finset X) :
    firstTreeIncreasingTerm (r+1) p hp b k x (Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) =
      firstTreeIncreasingTerm r p (fun i hi => hp i (by omega)) b k x S *
        b (r+1) T * firstTreeSupportEdge k (S ⟨p r, by have := hp r (by omega); omega⟩) T := by
  have hs (i : Fin (r+1)) :
      (Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) i.castSucc = S i := by
    simp only [Fin.snoc_castSucc]
  have hn : (∏ i : Fin (r+2), b i.val ((Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) i)) =
      (∏ i : Fin (r+1), b i.val (S i)) * b (r+1) T := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  have he : (∏ j : Fin (r+1), firstTreeSupportEdge k
      ((Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) ⟨p j.val, by have := hp j.val j.isLt; omega⟩)
      ((Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) j.succ)) =
      (∏ j : Fin r, firstTreeSupportEdge k
        (S ⟨p j.val, by have := hp j.val (by omega); omega⟩) (S j.succ)) *
        firstTreeSupportEdge k (S ⟨p r, by have := hp r (by omega); omega⟩) T := by
    rw [Fin.prod_univ_castSucc]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro j hj
      congr 1
      · exact hs ⟨p j.val, by have := hp j.val (by omega); omega⟩
      · exact hs j.succ
    · congr 1
      · exact hs ⟨p r, by have := hp r (by omega); omega⟩
      · simp only [Fin.succ_last, Fin.snoc_last]
  have hzero : (Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) 0 = S 0 := hs 0
  simp only [firstTreeIncreasingTerm, hn, he, hzero]
  split_ifs
  · ac_rfl
  · simp only [zero_mul]

/-- The full support partition sum obeys exact leaf elimination,
before applying any row norm or rooted activity estimate. -/
theorem firstTreeIncreasingSum_leaf {X : Type*} [Countable X]
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r+1, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (x : X) :
    (∑' S, firstTreeIncreasingTerm (r+1) p hp b k x S) =
      ∑' S : Fin (r+1) → Finset X,
        firstTreeIncreasingTerm r p (fun i hi => hp i (by omega)) b k x S *
          (∑' T, b (r+1) T * firstTreeSupportEdge k
            (S ⟨p r, by have := hp r (by omega); omega⟩) T) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (r+2) => Finset X)).tsum_eq]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  apply tsum_congr
  intro S
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro T
  change firstTreeIncreasingTerm (r+1) p hp b k x (Fin.snoc (α := fun _ : Fin (r+2) => Finset X) S T) = _
  rw [firstTreeIncreasingTerm_snoc]
  ac_rfl

/-- Paying a support-size factor at one input is exactly multiplication
of that input's activity, with no change in the contraction endpoints. -/
theorem firstTreeIncreasingTerm_update {X : Type*}
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (x : X) (S : Fin (r+1) → Finset X) (j : Fin (r+1)) :
    firstTreeIncreasingTerm r p hp
      (Function.update b j.val (fun T => b j.val T * T.card)) k x S =
        firstTreeIncreasingTerm r p hp b k x S * (S j).card := by
  unfold firstTreeIncreasingTerm
  have hprod : (∏ i : Fin (r+1),
      Function.update b j.val (fun T => b j.val T * T.card) i.val (S i)) =
        (∏ i : Fin (r+1), b i.val (S i)) * (S j).card := by
    calc
      _ = ∏ i : Fin (r+1), b i.val (S i) *
          (if i = j then ((S j).card : ℝ≥0∞) else 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hij : i = j
        · subst i; simp
        · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [Function.update_of_ne hval, hij]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [hprod]
  split_ifs
  · ac_rfl
  · simp only [zero_mul]

/-- A complete leaf elimination step on the infinite support sum. The
rooted bound is on the last input alone; its support-size cost is
inserted at its actual parent. -/
theorem firstTreeIncreasingSum_leaf_bound {X : Type*} [Countable X]
    (r : ℕ) (p : ℕ → ℕ) (hp : ∀ i < r+1, p i ≤ i)
    (b : ℕ → Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (x : X)
    (G δ : ℝ≥0∞) (hrow : ∀ y, (∑' z, k y z) ≤ G)
    (hb : ∀ y, (∑' T : {T : Finset X // y ∈ T}, b (r+1) T.val) ≤ δ) :
    (∑' S, firstTreeIncreasingTerm (r+1) p hp b k x S) ≤
      (∑' S, firstTreeIncreasingTerm r p (fun i hi => hp i (by omega))
        (Function.update b (p r) (fun T => b (p r) T * T.card)) k x S) * (G*δ) := by
  rw [firstTreeIncreasingSum_leaf, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro S
  have h := mul_le_mul_of_nonneg_left
    (firstTreeSupportEdge_leaf_bound (b (r+1)) k G δ hrow hb
      (S ⟨p r, by have := hp r (by omega); omega⟩))
    (bot_le : 0 ≤ firstTreeIncreasingTerm r p (fun i hi => hp i (by omega)) b k x S)
  rw [firstTreeIncreasingTerm_update r p _ b k x S
    ⟨p r, by have := hp r (by omega); omega⟩]
  convert h using 1 <;> ac_rfl

end TiltedIsing.Impl.RG
