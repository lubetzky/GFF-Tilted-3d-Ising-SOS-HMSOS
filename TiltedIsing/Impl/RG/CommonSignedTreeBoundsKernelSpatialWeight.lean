-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers

import Mathlib.Tactic

/-! # Spatial weights on the actual selected Wick lines

Child edge costs and Wick edge costs enter as sums of square roots. The
rooted change of coordinates uses the same edges and the same occurrence
slots as the signed contraction.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped BigOperators

/-- Lattice positions of the black and white occurrences selected for line `i`. -/
@[expose] def wickLineSites {q n l : ℕ} (c : ContractionHistory q l)
    (x : Fin (q + q + n) → ℤ × ℤ) (i : Fin l) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (x (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding c i))),
    x (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding c i))))

/-- Exact cost of all child spatial edges and all selected Wick tree lines.
The child graphs may have different degrees and keep every occurrence. -/
@[expose] noncomputable def fullWickTreeCost {r q n l : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (T : (i : Fin (r + 1)) → SimpleGraph (Fin (a.words i).length))
    (c : ContractionHistory q l) (x : Fin (q + q + n) → ℤ × ℤ) (s : ℝ) : ℝ :=
  (∑ i, conditionalRGPositionTreeCost s (fun j => x ((a.words i).get j)) (T i)) +
    ∑ i, conditionalRGScaledEdgeLength s (wickLineSites c x i).1 (wickLineSites c x i).2

/-- The strong exponential weight factors over the actual child trees
and the rooted parent lines. The covariance product is reindexed with
the same parent-line equivalence as in the signed Wick row. -/
theorem fullWickTreeWeight_parent_product {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (T : (i : Fin (r + 1)) → SimpleGraph (Fin (a.words i).length))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (c : ContractionHistory q S.toList.length)
    (x : Fin (q + q + n) → ℤ × ℤ) (C : Matrix (Fin q) (Fin q) ℂ) (κ s : ℝ) :
    let k := jetKernelOneStepParentLineIndex S hS root
    let lineWeight := fun j =>
      Real.exp (κ * conditionalRGScaledEdgeLength s (wickLineSites c x j).1 (wickLineSites c x j).2)
    ‖contractionCovarianceProduct C c‖ * Real.exp (κ * fullWickTreeCost a T c x s) =
      (∏ i, Real.exp (κ * conditionalRGPositionTreeCost s (fun j => x ((a.words i).get j)) (T i))) *
      ∏ v : {v : Fin (r + 1) // v ≠ root},
        ‖C (jetKernelOneStepHistoryBlackEmbedding c (k v))
          (jetKernelOneStepHistoryWhiteEmbedding c (k v))‖ * lineWeight (k v) := by
  intro k lineWeight
  have hsplit : Real.exp (κ * fullWickTreeCost a T c x s) =
      (∏ i, Real.exp (κ * conditionalRGPositionTreeCost s (fun j => x ((a.words i).get j)) (T i))) *
      ∏ j, lineWeight j := by
    simp only [fullWickTreeCost, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum, lineWeight]
  rw [hsplit, mul_left_comm, jetKernelOneStep_parent_row_product S hS root c C lineWeight]

/-- The Euclidean source edge uses the same line moment as the product
norm edge at the enlarged constant `κ * √(√2)`. -/
theorem sourceWickEdgeWeight_le_lineWeight (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (x y : ℤ × ℤ) :
    Real.exp (κ * conditionalRGScaledEdgeLength s x y) ≤
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (x - y) := by
  have he : (((x.1 : ℝ) - y.1), ((x.2 : ℝ) - y.2)) = rgIntegerDisplacement (x - y) := by
    ext <;> simp [rgIntegerDisplacement]
  unfold conditionalRGScaledEdgeLength jetKernelOneStepLineWeight
  rw [he]
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ
  calc
    _ ≤ Real.sqrt (Real.sqrt 2 * (s * ‖rgIntegerDisplacement (x - y)‖)) := by
      apply Real.sqrt_le_sqrt
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hs
    _ = _ := Real.sqrt_mul (Real.sqrt_nonneg _) _

/-- The strong spatial weight on a rooted shell row is summable in its
free translation coordinate under the existing primitive line estimate. -/
theorem sourceWickEdge_row_sum {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (a b : JetLeg) (u v : ℤ × ℤ) (B : ℝ)
    (htrans : ∀ t l m, g.value (l.1, l.2 + t) (m.1, m.2 + t) = g.value l m)
    (hgs : Summable (fun x => ‖g.value (a, x) (b, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x))
    (hgB : (∑' x, ‖g.value (a, x) (b, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x) ≤ B) :
    let row := fun x => ‖g.value (a, u + x) (b, v)‖ *
      Real.exp (κ * conditionalRGScaledEdgeLength s (u + x) v)
    Summable row ∧ (∑' x, row x) ≤ B := by
  intro row
  obtain ⟨⟨hS, hB⟩, _⟩ := jetKernelOneStep_pair_row_sum g.value htrans
    (κ * Real.sqrt (Real.sqrt 2)) s B a b u v hgs hgB
  have hle x := mul_le_mul_of_nonneg_left (sourceWickEdgeWeight_le_lineWeight κ s hκ hs
    (u + x) v) (norm_nonneg (g.value (a, u + x) (b, v)))
  have hsum : Summable row :=
    hS.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hle
  exact ⟨hsum, (hsum.tsum_le_tsum hle hS).trans hB⟩

end TiltedIsing.Impl.RG.Packet3
