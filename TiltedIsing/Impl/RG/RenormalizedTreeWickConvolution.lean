-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import Mathlib.Tactic

/-!
# Absolute spatial convolution on the actual Wick graph

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The estimates sum the pinned child anchors, using parent
edges extracted from the actual graph. They retain arbitrary real shell
offsets, all coordinate derivative orders, and both localization moments.
For a Wick spanning tree the parent-edge map is a bijection onto all its
edges, as proved in RenormalizedTreeWickAnchors. These are spatial bounds
before the remaining forest integrals and nested local insertions.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

private theorem wickConvolution_product_rows
    {I X : Type*} [Fintype I] (row : I → X → ℝ) (B : I → ℝ)
    (hn : ∀ i x, 0 ≤ row i x) (hs : ∀ i, Summable (row i))
    (hb : ∀ i, ∑' x, row i x ≤ B i) :
    Summable (fun y : I → X => ∏ i, row i (y i)) ∧
      (∑' y : I → X, ∏ i, row i (y i)) ≤ ∏ i, B i := by
  have hfinite (S : Finset (I → X)) :
      (∑ y ∈ S, ∏ i, row i (y i)) ≤ ∏ i, B i := by
    let box : I → Finset X := fun i => S.image (fun y => y i)
    calc
      _ ≤ ∑ y ∈ Fintype.piFinset box, ∏ i, row i (y i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem (fun y => y i) hy
        · intro y _ _
          exact Finset.prod_nonneg (fun i _ => hn i (y i))
      _ = ∏ i, ∑ x ∈ box i, row i x := (Finset.prod_univ_sum box row).symm
      _ ≤ ∏ i, B i := by
        apply Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg (fun x _ => hn i x))
        intro i _
        exact ((hs i).sum_le_tsum (box i) (fun x _ => hn i x)).trans (hb i)
  exact ⟨summable_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hn i (y i))) hfinite,
    Real.tsum_le_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hn i (y i))) hfinite⟩

/-- All pinned child-anchor sums are controlled by the product of the
individual parent-edge row bounds. No chosen numbering or external path
is a hypothesis; coordinates are extracted from the graph itself. -/
theorem renormalizedGraphAnchor_product_summable
    {V X : Type*} [Fintype V] [AddCommGroup X]
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (row : {v : V // v ≠ root} → X → ℝ) (B : {v : V // v ≠ root} → ℝ)
    (hn : ∀ i y, 0 ≤ row i y) (hs : ∀ i, Summable (row i))
    (hb : ∀ i, ∑' y, row i y ≤ B i) :
    Summable (fun x : {x : V → X // x root = 0} =>
      ∏ i, row i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))) ∧
    (∑' x : {x : V → X // x root = 0},
      ∏ i, row i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))) ≤ ∏ i, B i := by
  let e := renormalizedGraphAnchorEquiv (X := X) G hc root
  have h := wickConvolution_product_rows row B hn hs hb
  have heq (d : {v : V // v ≠ root} → X) :
      (∏ i, row i ((e d).1 i.1 - (e d).1 (renormalizedAnchorParent G hc root i))) =
        ∏ i, row i (d i) := by
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    exact congrFun (e.left_inv d) i
  refine ⟨e.summable_iff.mp (by simpa only [Function.comp_def, heq] using h.1), ?_⟩
  rw [← e.tsum_eq]
  simpa only [heq] using h.2

/-- Absolute convergence with the Gram determinant INSIDE the actual
anchor sum. Only its individual Gram vectors and individual shell rows
are inputs, never a contracted scalar bound (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedGraphAnchor_gram_contraction
    {V X H : Type*} [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (edge : {v : V // v ≠ root} → X → ℂ)
    (B : {v : V // v ≠ root} → ℝ)
    (hs : ∀ i, Summable (fun y => ‖edge i y‖))
    (hb : ∀ i, ∑' y, ‖edge i y‖ ≤ B i)
    (left right : {x : V → X // x root = 0} → Fin m → H)
    (hl : ∀ x i, ‖left x i‖ ≤ 1) (hr : ∀ x i, ‖right x i‖ ≤ 1) :
    let f := fun x : {x : V → X // x root = 0} =>
      (∏ i, edge i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))) *
        (Matrix.of fun i j => inner ℂ (left x i) (right x j)).det
    Summable (fun x => ‖f x‖) ∧ ‖∑' x, f x‖ ≤ ∏ i, B i := by
  intro f
  have hp := renormalizedGraphAnchor_product_summable G hc root
    (fun i y => ‖edge i y‖) B (fun _ _ => norm_nonneg _) hs hb
  have hpoint (x : {x : V → X // x root = 0}) :
      ‖f x‖ ≤ ∏ i, ‖edge i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))‖ := by
    dsimp only [f]
    rw [norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_left
      (shortMemory_normalized_gram_det_le_one _ _ (hl x) (hr x))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (mul_one _)
  have habs := hp.1.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  exact ⟨habs, (norm_tsum_le_tsum_norm habs).trans
    ((habs.tsum_le_tsum hpoint hp.1).trans hp.2)⟩

/-- The actual shell derivative rows, with arbitrary real shifts and
localization moments, can be summed on every actual connected forest.
One constant family is chosen before the graph, root, degree, scales,
flavors, offsets and derivative assignments (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedGraphAnchor_shell_moments (D : InfraredShellData) :
    ∃ C : ℕ → ℕ → ℝ, (∀ a b, 0 < C a b) ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (root : V)
      (h : {v : V // v ≠ root} → ℕ) (flavor : {v : V // v ≠ root} → Fin 2)
      (a b r : {v : V // v ≠ root} → ℕ) (hr : ∀ i, r i ≤ 2)
      (offset : {v : V // v ≠ root} → ℝ × ℝ),
      let row := fun i (z : ℤ × ℤ) =>
        ‖shellMultiPartial (shellCovarianceInterpolation D (h i) (flavor i)) (a i, b i)
          (((z.1 : ℝ), (z.2 : ℝ)) + offset i)‖ *
        (1 + infraredScale D (h i) * momentumNorm
          (((z.1 : ℝ), (z.2 : ℝ)) + offset i)) ^ r i
      Summable (fun x : {x : V → ℤ × ℤ // x root = 0} =>
        ∏ i, row i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))) ∧
      (∑' x : {x : V → ℤ × ℤ // x root = 0},
        ∏ i, row i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))) ≤
          ∏ i, C (a i) (b i) * infraredScale D (h i) ^ (a i + b i) / infraredScale D (h i) := by
  choose C hC hb using renormalizedRealShift_shell_moments D
  refine ⟨C, hC, ?_⟩
  intro V _ G hc root h flavor a b r hr offset row
  apply renormalizedGraphAnchor_product_summable G hc root row
  · intro i z
    have hs0 : 0 ≤ infraredScale D (h i) := by
      exact (div_pos D.dStar.property (by positivity)).le
    have hlen := mul_nonneg hs0 (momentumNorm_nonneg (((z.1 : ℝ), (z.2 : ℝ)) + offset i))
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)
  · intro i
    exact (hb (a i) (b i) (h i) (flavor i) (offset i) (r i) (hr i)).1
  · intro i
    exact (hb (a i) (b i) (h i) (flavor i) (offset i) (r i) (hr i)).2

end TiltedIsing.Impl.RG
