-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Trees.RootedTree
import Mathlib.Tactic

/-! # Stability of the rooted criterion under an O(rho) source envelope

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The source radius is chosen after the negative node
margin and before the finite source set. No smallness of the fixed
contraction-kernel row norm is required.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl

/-- A strict rooted margin absorbs an arbitrary additional source
activity with anchored norm H*rho. The radius is independent of the
source set, its cardinality, and its locations. This is an internal
helper, not a hypothesis added to the source node. -/
theorem firstSourceRooted_stable_of_margin
    {X : Type*} [Countable X] (b : Finset X → ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (G u δ H : ℝ)
    (hG : 0 ≤ G) (hu : 0 < u) (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G)
    (hb : ∀ x : X, (∑' S : {S : Finset X // x ∈ S},
      b S.val * rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ ENNReal.ofReal δ)
    (hmargin : G*δ < u) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
      ∀ source : Finset X → ℝ≥0∞,
      (∀ x : X, (∑' S : {S : Finset X // x ∈ S},
        source S.val * rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤
          ENNReal.ofReal (H*ρ)) →
      ∀ S : Finset X,
        treeSum (fun S => b S + source S) k S ≤
          (b S + source S) * rootedTreeExpWeight (ENNReal.ofReal u) S := by
  let ρ₀ := (u-G*δ)/(2*(G+1)*(H+1))
  have hρ₀ : 0 < ρ₀ := div_pos (sub_pos.mpr hmargin) (by positivity)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρsmall source hsource S
  have hsmall : G*(δ+H*ρ) ≤ u := by
    have hh : ρ*(2*(G+1)*(H+1)) ≤ u-G*δ :=
      (le_div_iff₀ (by positivity : 0 < 2*(G+1)*(H+1))).mp hρsmall
    have hGH : 0 ≤ G*H*ρ := by positivity
    have hcomp : G*H*ρ ≤ ρ*(2*(G+1)*(H+1)) := by
      have hm : G*H ≤ 2*(G+1)*(H+1) := by nlinarith
      nlinarith
    nlinarith
  have hsup : (⨆ x, ∑' y, k x y) ≤ ENNReal.ofReal G := iSup_le hrow
  apply rootedTree_bound (fun S => b S + source S) k _ (ENNReal.ofReal u)
    (ENNReal.ofReal (δ+H*ρ)) rfl (lt_of_le_of_lt hsup ENNReal.ofReal_lt_top) _ _ S
  · intro x
    simp_rw [add_mul,ENNReal.tsum_add]
    apply (add_le_add (hb x) (hsource x)).trans_eq
    exact (ENNReal.ofReal_add hδ (by positivity)).symm
  · apply (mul_le_mul_of_nonneg_right hsup bot_le).trans
    rw [← ENNReal.ofReal_mul hG]
    exact ENNReal.ofReal_le_ofReal hsmall

end TiltedIsing.Impl.RG
