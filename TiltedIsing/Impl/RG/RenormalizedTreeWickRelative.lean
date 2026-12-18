-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickConvolution
import Mathlib.Tactic

/-!
# Joint relative-position and real-offset anchor summation

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Shell offsets may depend on every child relative
coordinate and on the Taylor parameters. After extracting the actual
rooted graph, uniform row bounds justify the joint infinite sum, rather
than only a succession of formally defined sums. The endpoint weight is
an individual summable coefficient envelope, not a contracted amplitude.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Sum all child relative coordinates jointly with the actual pinned
anchors. The uniform row hypotheses precede their contraction and allow
arbitrary dependence on the relative coordinates (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedGraphAnchor_relative_majorant
    {V X Y : Type*} [Fintype V] [AddCommGroup X]
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (row : Y → {v : V // v ≠ root} → X → ℝ)
    (B : {v : V // v ≠ root} → ℝ)
    (hn : ∀ y i z, 0 ≤ row y i z)
    (hs : ∀ y i, Summable (row y i))
    (hb : ∀ y i, ∑' z, row y i z ≤ B i)
    (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hws : Summable w) :
    let f := fun p : Y × {x : V → X // x root = 0} =>
      w p.1 * ∏ i, row p.1 i
        (p.2.1 i.1 - p.2.1 (renormalizedAnchorParent G hc root i))
    Summable f ∧ (∑' p, f p) ≤ (∑' y, w y) * ∏ i, B i := by
  intro f
  have hrow (y : Y) := renormalizedGraphAnchor_product_summable G hc root
    (row y) B (hn y) (hs y) (hb y)
  have hinner (y : Y) : Summable (fun x => f (y, x)) := (hrow y).1.mul_left (w y)
  have hn' (p : Y × {x : V → X // x root = 0}) : 0 ≤ f p :=
    mul_nonneg (hw p.1) (Finset.prod_nonneg (fun i _ => hn p.1 i _))
  have hpoint (y : Y) : (∑' x, f (y, x)) ≤ w y * ∏ i, B i := by
    change (∑' x : {x : V → X // x root = 0}, w y *
      ∏ i, row y i (x.1 i.1 - x.1 (renormalizedAnchorParent G hc root i))) ≤ _
    rw [(hrow y).1.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hrow y).2 (hw y)
  have hout : Summable (fun y => ∑' x, f (y, x)) :=
    (hws.mul_right (∏ i, B i)).of_nonneg_of_le
      (fun y => tsum_nonneg (fun x => hn' (y, x))) hpoint
  have hsum := (summable_prod_of_nonneg hn').mpr ⟨hinner, hout⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]
  exact (hout.tsum_le_tsum hpoint (hws.mul_right _)).trans_eq (hws.tsum_mul_right _)

/-- Absolute joint convergence with a Gram determinant inside the sum;
the residual Gram vectors may depend on ALL relative and anchor positions.
This is the spatial majorization needed before exchanging the nested
child sums and the forest integral (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedGraphAnchor_relative_gram
    {V X Y H : Type*} [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (edge : Y → {v : V // v ≠ root} → X → ℂ)
    (B : {v : V // v ≠ root} → ℝ)
    (hs : ∀ y i, Summable (fun z => ‖edge y i z‖))
    (hb : ∀ y i, ∑' z, ‖edge y i z‖ ≤ B i)
    (w : Y → ℂ) (hws : Summable (fun y => ‖w y‖))
    (left right : Y × {x : V → X // x root = 0} → Fin m → H)
    (hl : ∀ p i, ‖left p i‖ ≤ 1) (hr : ∀ p i, ‖right p i‖ ≤ 1) :
    let f := fun p : Y × {x : V → X // x root = 0} =>
      w p.1 * (∏ i, edge p.1 i
        (p.2.1 i.1 - p.2.1 (renormalizedAnchorParent G hc root i))) *
          (Matrix.of fun i j => inner ℂ (left p i) (right p j)).det
    Summable (fun p => ‖f p‖) ∧
      (∑' p, ‖f p‖) ≤ (∑' y, ‖w y‖) * ∏ i, B i := by
  intro f
  have hp := renormalizedGraphAnchor_relative_majorant G hc root
    (fun y i z => ‖edge y i z‖) B (fun _ _ _ => norm_nonneg _) hs hb
    (fun y => ‖w y‖) (fun _ => norm_nonneg _) hws
  have hpoint (p : Y × {x : V → X // x root = 0}) :
      ‖f p‖ ≤ ‖w p.1‖ * ∏ i, ‖edge p.1 i
        (p.2.1 i.1 - p.2.1 (renormalizedAnchorParent G hc root i))‖ := by
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_left
      (shortMemory_normalized_gram_det_le_one _ _ (hl p) (hr p))
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).trans_eq
        (mul_one _)
  have habs := hp.1.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  exact ⟨habs, (habs.tsum_le_tsum hpoint hp.1).trans hp.2⟩

end TiltedIsing.Impl.RG
