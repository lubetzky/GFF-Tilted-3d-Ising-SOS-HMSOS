-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesDepthBound
import Mathlib.Tactic

/-! # Arbitrarily small explicit marked-tree series for actual inputs

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. This theorem uses the actual thin/fat support activities
and their proved large-beta estimates. In particular there is no new
smallness or finite-attachment hypothesis on the admissible family.
The global comparison with labelled cumulants remains separate.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl Lozenge

/-- After fixing any finite propagator row norm, the explicit support
tree series is arbitrarily small at every anchor for sufficiently large
beta, uniformly in every admissible coefficient parameter. -/
theorem firstTreeActualDepthSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 ≤ G)
    (hk : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        ⨆ h, ∑' t : FirstTreeDepthCarrier HexVertex h S.val,
          firstTreeDepthTerm (firstTreeInputSupportActivity F β K ξ pressure) k h S.val t) ≤
        ENNReal.ofReal ε := by
  let v := pressure/16
  let δ := min ε (v/(G+1))
  have hv : 0 < v := by dsimp [v]; positivity
  have hden : 0 < G+1 := by linarith
  have hδ : 0 < δ := lt_min hε (div_pos hv hden)
  have hrow : (⨆ x, ∑' y, k x y) ≤ ENNReal.ofReal G := iSup_le hk
  have hmul : (⨆ x, ∑' y, k x y)*ENNReal.ofReal δ ≤ ENNReal.ofReal v := by
    apply (mul_le_mul_of_nonneg_right hrow (bot_le : 0 ≤ ENNReal.ofReal δ)).trans
    rw [← ENNReal.ofReal_mul hG]
    apply ENNReal.ofReal_le_ofReal
    have hd : δ ≤ v/(G+1) := min_le_right _ _
    have hgd : G*δ ≤ G*(v/(G+1)) := mul_le_mul_of_nonneg_left hd hG
    have hg : G*(v/(G+1)) ≤ v := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    exact hgd.trans hg
  filter_upwards [firstTreeInputSupportActivity_small F K pressure hP δ hδ] with β hb
  intro hβ ξ hξ root
  exact (firstTreeDepthSeries_anchored_bound _ k _ (ENNReal.ofReal v) (ENNReal.ofReal δ)
    rfl (lt_of_le_of_lt hrow ENNReal.ofReal_lt_top) ENNReal.ofReal_ne_top
    (hb hβ ξ hξ) hmul root).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))

/-- The anchored full positive majorant is summable as a real series,
not merely bounded under a convention for nonsummable real sums. -/
theorem firstTreeActualDepthSeries_summable {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 ≤ G)
    (hk : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
      Summable (fun S : {S : Finset HexVertex // root ∈ S} =>
        (⨆ h, ∑' t : FirstTreeDepthCarrier HexVertex h S.val,
          firstTreeDepthTerm (firstTreeInputSupportActivity F β K ξ pressure) k h S.val t).toReal) := by
  filter_upwards [firstTreeActualDepthSeries_small F K pressure hP k G hG hk 1 (by norm_num)]
    with β hb
  intro hβ ξ hξ root
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb hβ ξ hξ root))

end TiltedIsing.Impl.RG
