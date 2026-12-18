-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesFatActivity
import Mathlib.Tactic

/-! # The actual first-step input activities satisfy the tree criterion

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Thin and fat input activities are summed on their actual
supports. The contraction-kernel norm can be any fixed finite number;
it is the input activity that is made small by increasing beta.
This module bounds the rooted support recursion. The comparison of the
infinite cumulant series with that recursion remains separate.
-/

public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Combined thin and fat support activity after the single-node estimates.
Every pattern with the same support contributes to the corresponding fibre. -/
@[expose] noncomputable def firstTreeInputSupportActivity {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K : ℝ) (ξ : Ξ) (pressure : ℝ) (S : Finset HexVertex) : ℝ≥0∞ :=
  firstTreeSupportActivity rgPlanarPatternSupportFinset (firstTreeThinPatternActivity F β K) S +
    firstTreeSupportActivity rgPlanarPatternSupportFinset (firstTreeFatPatternActivity F β ξ pressure) S

/-- The actual combined input-node activities satisfy an arbitrarily small
anchored criterion with the same fixed positive size weight `v=P/16`. -/
theorem firstTreeInputSupportActivity_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeInputSupportActivity F β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) S.val) ≤
            ENNReal.ofReal δ := by
  filter_upwards [firstTreeThinSupportActivity_small F K (pressure/16) (δ/2)
    (by positivity) (by positivity),
    firstTreeFatSupportActivity_small F pressure hP (δ/2) (by positivity)] with β ht hf
  intro hβ ξ hξ root
  unfold firstTreeInputSupportActivity
  simp_rw [add_mul, ENNReal.tsum_add]
  apply (add_le_add (ht hβ ξ hξ root) (hf hβ ξ hξ root)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ δ/2)
    (by positivity : (0 : ℝ) ≤ δ/2)]
  congr 1
  ring

/-- Rooted support-tree summability for the actual input envelopes,
uniformly in every admissible parameter and root support. The kernel's
finite row norm is fixed before beta, and is not assumed small. -/
theorem firstTreeInputSupportActivity_tree_bound {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 ≤ G)
    (hk : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ S : Finset HexVertex,
      TiltedIsing.Impl.treeSum (firstTreeInputSupportActivity F β K ξ pressure) k S ≤
        firstTreeInputSupportActivity F β K ξ pressure S *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) S := by
  let v := pressure/16
  let δ := v/(G+1)
  have hv : 0 < v := by dsimp [v]; positivity
  have hδ : 0 < δ := div_pos hv (by linarith)
  have hrow : (⨆ x, ∑' y, k x y) ≤ ENNReal.ofReal G := iSup_le hk
  have hmul : (⨆ x, ∑' y, k x y) * ENNReal.ofReal δ ≤ ENNReal.ofReal v := by
    apply (mul_le_mul_of_nonneg_right hrow (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal δ)).trans
    rw [← ENNReal.ofReal_mul hG]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < G+1)).mpr
    nlinarith
  filter_upwards [firstTreeInputSupportActivity_small F K pressure hP δ hδ] with β hb
  intro hβ ξ hξ S
  exact TiltedIsing.Impl.rootedTree_bound _ k _ (ENNReal.ofReal v) (ENNReal.ofReal δ)
    rfl (lt_of_le_of_lt hrow ENNReal.ofReal_lt_top) (hb hβ ξ hξ) hmul S

end TiltedIsing.Impl.RG
