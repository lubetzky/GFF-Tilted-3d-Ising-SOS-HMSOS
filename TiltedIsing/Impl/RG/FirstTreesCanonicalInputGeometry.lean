-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPlanarInputGraph
public import TiltedIsing.Impl.RG.CanonicalCoefficients
import Mathlib.Tactic

/-! # Geometry of every actual admissible planar input tuple

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. These bounds apply to every RG planar pattern and
therefore to both parts of every common coefficient split, including
the planar representatives used by `canonicalCoefficients`.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The original planar support is connected in the actual honeycomb
graph; its finite and set carriers give the same induced graph. -/
theorem firstTreeRGPlanarSupport_connected (P : RGPlanarPattern) :
    (honeycomb.induce (↑(rgPlanarPatternSupportFinset P) : Set HexVertex)).Connected := by
  rw [rgPlanarPatternSupportFinset_coe]
  exact P.property.2.2

/-- All complete input supports can be connected internally on their
original labelled carrier. No coefficient or thin/fat assumption is
needed: this includes the entire canonical input family. -/
theorem firstTreeRGPlanarInputs_within {V : Type*}
    (P : V → RGPlanarPattern)
    (x y : FirstTreePlanarSupportSlot (fun i => rgPlanarPatternSupportFinset (P i)))
    (hxy : x.1 = y.1) :
    (firstTreePlanarInputGraph (fun i => rgPlanarPatternSupportFinset (P i))).Reachable x y :=
  firstTreePlanarInputGraph_within _ (fun i => firstTreeRGPlanarSupport_connected (P i)) x y hxy

/-- The internal traversal reserve is linear in the total number of
actual dimers, uniformly over all thin and fat input tuples. -/
theorem firstTreeRGPlanarInputs_cost_le {V : Type*} [Fintype V]
    (P : V → RGPlanarPattern) :
    (∑ e ∈ (firstTreePlanarInputGraph (fun i => rgPlanarPatternSupportFinset (P i))).edgeFinset,
      firstTreeMappedEdgeCost (fun x => firstTreePlanarOccurrence x.2.val) e) ≤
        6*∑ i : V, (rgPlanarPatternSize (P i) : ℝ) := by
  apply (firstTreePlanarInputGraph_cost_le _).trans_eq
  simp_rw [rgPlanarPatternSupportFinset_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  ring

/-- A smaller positive spatial exponent simultaneously pays the fixed
weighted propagator/leg norm and the internal linear-size reserve.
The choice is independent of the input patterns and their number. -/
theorem firstTreeSpatialExponent_exists (edgeExponent reserve : ℝ)
    (hedge : 0 < edgeExponent) (hreserve : 0 < reserve) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ edgeExponent ∧ 12*a ≤ reserve ∧ a ≤ 1 := by
  let a := min (edgeExponent/2) (min (reserve/12) 1)
  refine ⟨a,lt_min (by positivity) (lt_min (by positivity) zero_lt_one),?_,?_,?_⟩
  · have h := min_le_left (edgeExponent/2) (min (reserve/12) 1)
    change 2*min (edgeExponent/2) (min (reserve/12) 1) ≤ edgeExponent
    linarith
  · have h := (min_le_right (edgeExponent/2) (min (reserve/12) 1)).trans
      (min_le_left (reserve/12) 1)
    change 12*min (edgeExponent/2) (min (reserve/12) 1) ≤ reserve
    linarith
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- The entire internal geometric weight is absorbed in the same
linear-size node reserve before any tree or input summation. -/
theorem firstTreeRGPlanarInputs_weight_absorbed {V : Type*} [Fintype V]
    (P : V → RGPlanarPattern) (a reserve : ℝ) (ha : 0 ≤ a) (hr : 12*a ≤ reserve) :
    Real.exp (2*a*(∑ e ∈
      (firstTreePlanarInputGraph (fun i => rgPlanarPatternSupportFinset (P i))).edgeFinset,
        firstTreeMappedEdgeCost (fun x => firstTreePlanarOccurrence x.2.val) e)) ≤
      Real.exp (reserve*∑ i : V, (rgPlanarPatternSize (P i) : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_left (firstTreeRGPlanarInputs_cost_le P)
    (show 0 ≤ 2*a by positivity)
  have hs : 0 ≤ ∑ i : V, (rgPlanarPatternSize (P i) : ℝ) :=
    Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hr hs]

end TiltedIsing.Impl.RG
