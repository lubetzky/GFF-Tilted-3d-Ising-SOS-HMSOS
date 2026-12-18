-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeAnchorCoordinates
import Mathlib.Tactic

/-!
# Summing child configurations and weighted tree lines

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
Internal child coordinates are kept as variables while the tree anchors
are integrated. The tree-line offsets may depend on all child coordinates;
the row bound is uniform in these offsets.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Independent nonnegative summable child configurations, with a
different configuration type allowed at every vertex. -/
theorem jetKernelOneStep_dependent_product_rows
    {s : ℕ} {Y : Fin s → Type*}
    (A : (i : Fin s) → Y i → ℝ) (N : Fin s → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' y, A i y ≤ N i) :
    Summable (fun y : (i : Fin s) → Y i => ∏ i, A i (y i)) ∧
      (∑' y : (i : Fin s) → Y i, ∏ i, A i (y i)) ≤ ∏ i, N i := by
  have hfinite (S : Finset ((i : Fin s) → Y i)) :
      (∑ y ∈ S, ∏ i, A i (y i)) ≤ ∏ i, N i := by
    let box : (i : Fin s) → Finset (Y i) := fun i => S.image (fun y => y i)
    calc
      _ ≤ ∑ y ∈ Fintype.piFinset box, ∏ i, A i (y i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem (fun y => y i) hy
        · intro y _ _
          exact Finset.prod_nonneg (fun i _ => hA i (y i))
      _ = ∏ i, ∑ y ∈ box i, A i y := (Finset.prod_univ_sum box A).symm
      _ ≤ ∏ i, N i := by
        apply Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg (fun y _ => hA i y))
        intro i _
        exact ((hs i).sum_le_tsum (box i) (fun y _ => hA i y)).trans (hN i)
  exact ⟨summable_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hA i (y i))) hfinite,
    Real.tsum_le_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hA i (y i))) hfinite⟩

/-- Tree-line integration and complete child-coordinate summation.

`parent`, `hp` are a rooted topological numbering of
one spanning tree; `A i` is the weighted absolute input kernel in relative
coordinates, including its label sum; `row` is the weighted absolute
tree-line covariance; `hN`, `hB` are their separate ℓ¹ bounds. `offset`
contains the actual relative positions of the chosen occurrences.
`hF` is the pointwise consequence of (W1)–(W2) and the determinant
bound, represented by `D`. The conclusion is absolute convergence of
the integrated expression and its product norm bound. No already
contracted kernel estimate is a hypothesis.
-/
theorem jetKernelOneStep_tree_spatial_bound
    {X : Type*} [AddCommGroup X] {r : ℕ} {Y : Fin (r + 1) → Type*}
    (parent : Fin r → Fin (r + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (A : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hAs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' y, A i y ≤ N i)
    (row : Fin r → X → ℝ) (B : Fin r → ℝ)
    (hrow : ∀ i x, 0 ≤ row i x) (hrs : ∀ i, Summable (row i))
    (hB : ∀ i, ∑' x, row i x ≤ B i)
    (offset : ((i : Fin (r + 1)) → Y i) → Fin r → X)
    (D : ℝ) (hD : 0 ≤ D)
    (F : ((i : Fin (r + 1)) → Y i) →
      {x : Fin (r + 1) → X // x 0 = 0} → ℂ)
    (hF : ∀ y x, ‖F y x‖ ≤ D * (∏ i, A i (y i)) *
      ∏ i, row i (x.1 i.succ - x.1 (parent i) + offset y i)) :
    (∀ y, Summable (fun x => ‖F y x‖)) ∧
      Summable (fun y => ∑' x, ‖F y x‖) ∧
      (∑' y, ∑' x, ‖F y x‖) ≤ D * (∏ i, N i) * ∏ i, B i := by
  have hBN : ∀ i, 0 ≤ B i := fun i =>
    (tsum_nonneg (hrow i)).trans (hB i)
  have hprodB : 0 ≤ ∏ i, B i := Finset.prod_nonneg (fun i _ => hBN i)
  have hc := jetKernelOneStep_dependent_product_rows A N hA hAs hN
  have hlines (y : (i : Fin (r + 1)) → Y i) :=
    renormalizedTreeAnchor_shifted_product_summable parent hp row (offset y) B hrow hrs hB
  have hfactor (y : (i : Fin (r + 1)) → Y i) : 0 ≤ D * ∏ i, A i (y i) :=
    mul_nonneg hD (Finset.prod_nonneg (fun i _ => hA i (y i)))
  have habs (y : (i : Fin (r + 1)) → Y i) : Summable (fun x => ‖F y x‖) :=
    ((hlines y).1.mul_left (D * ∏ i, A i (y i))).of_nonneg_of_le
      (fun _ => norm_nonneg _) (hF y)
  have hsum (y : (i : Fin (r + 1)) → Y i) :
      (∑' x, ‖F y x‖) ≤ (D * ∏ i, B i) * ∏ i, A i (y i) := by
    calc
      _ ≤ ∑' x : {x : Fin (r + 1) → X // x 0 = 0},
          D * (∏ i, A i (y i)) *
            ∏ i, row i (x.1 i.succ - x.1 (parent i) + offset y i) :=
        (habs y).tsum_le_tsum (hF y) ((hlines y).1.mul_left _)
      _ = D * (∏ i, A i (y i)) *
          ∑' x : {x : Fin (r + 1) → X // x 0 = 0},
            ∏ i, row i (x.1 i.succ - x.1 (parent i) + offset y i) :=
        tsum_mul_left
      _ ≤ D * (∏ i, A i (y i)) * ∏ i, B i :=
        mul_le_mul_of_nonneg_left (hlines y).2 (hfactor y)
      _ = _ := by ring
  have hmajor := hc.1.mul_left (D * ∏ i, B i)
  have houter := hmajor.of_nonneg_of_le (fun y => tsum_nonneg (fun x => norm_nonneg _)) hsum
  refine ⟨habs, houter, ?_⟩
  calc
    _ ≤ ∑' y : (i : Fin (r + 1)) → Y i,
        (D * ∏ i, B i) * ∏ i, A i (y i) := houter.tsum_le_tsum hsum hmajor
    _ = (D * ∏ i, B i) * ∑' y : (i : Fin (r + 1)) → Y i, ∏ i, A i (y i) :=
      tsum_mul_left
    _ ≤ (D * ∏ i, B i) * ∏ i, N i :=
      mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hD hprodB)
    _ = _ := by ring

end TiltedIsing.Impl.RG
