-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesWeightedCoverage
import Mathlib.Tactic

/-! # Coverage by connected inputs joined along contraction edges

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The input supports and the actual contraction endpoints
are kept in the graph. Different occurrences can map to the same site.
No geometric connectivity premise about the external set is needed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Connected input blocks joined according to a connected contraction
graph form a connected occurrence graph. External convolution legs can
be included as additional singleton blocks. -/
theorem firstTreeContractionGraph_connected {A I : Type*} [Nonempty A]
    (block : A → I) (inputs contractions : SimpleGraph A) (T : SimpleGraph I)
    (hT : T.Connected)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (hedge : ∀ i j, T.Adj i j → ∃ x y,
      block x = i ∧ block y = j ∧ contractions.Adj x y) :
    (inputs ⊔ contractions).Connected := by
  have lift {i j : I} (p : T.Walk i j) : ∀ x y,
      block x = i → block y = j → (inputs ⊔ contractions).Reachable x y := by
    induction p with
    | nil =>
      intro x y hx hy
      exact (hinput x y (hx.trans hy.symm)).mono le_sup_left
    | @cons i j k hij p ih =>
      intro x y hx hy
      obtain ⟨u,v,hu,hv,huv⟩ := hedge i j hij
      have hxu := (hinput x u (hx.trans hu.symm)).mono
        (show inputs ≤ inputs ⊔ contractions from le_sup_left)
      have huv' : (inputs ⊔ contractions).Reachable u v :=
        (SimpleGraph.Adj.reachable huv).mono le_sup_right
      exact hxu.trans (huv'.trans (ih v y hv hy))
  exact ⟨fun x y => lift (hT (block x) (block y)).some x y rfl rfl⟩

private theorem edge_sum_sup_le {A : Type*} [Fintype A]
    (G H : SimpleGraph A) [Fintype (G ⊔ H).edgeSet] (f : A → FieldOccurrence) :
    (∑ e ∈ (G ⊔ H).edgeFinset, firstTreeMappedEdgeCost f e) ≤
      (∑ e ∈ G.edgeFinset, firstTreeMappedEdgeCost f e) +
        ∑ e ∈ H.edgeFinset, firstTreeMappedEdgeCost f e := by
  rw [SimpleGraph.edgeFinset_sup]
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg (fun e _ => firstTreeMappedEdgeCost_nonneg f e))

/-- The external minimum tree length is paid by the sum of internal
support lengths and actual inter-input contraction lengths. The sole
factor two is the doubled traversal, independently of the number of
input vertices, field labels, or repeated sites. -/
theorem firstTreeContractionCoverage_bound {A I : Type*} [Fintype A] [Nonempty A]
    (block : A → I) (inputs contractions : SimpleGraph A) (T : SimpleGraph I)
    (hT : T.Connected)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (hedge : ∀ i j, T.Adj i j → ∃ x y,
      block x = i ∧ block y = j ∧ contractions.Adj x y)
    (f : A → FieldOccurrence) (S : Finset FieldOccurrence) (hS : S.Nonempty)
    (hcover : S ⊆ Finset.univ.image f) :
    anchoredTreeLength S ≤
      2*((∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost f e) +
        ∑ e ∈ contractions.edgeFinset, firstTreeMappedEdgeCost f e) := by
  apply (firstTreeAnchoredLength_le_twice_graph (inputs ⊔ contractions)
    (firstTreeContractionGraph_connected block inputs contractions T hT hinput hedge)
    f S hS hcover).trans
  convert (mul_le_mul_of_nonneg_left (edge_sum_sup_le inputs contractions f)
    (by norm_num : (0 : ℝ) ≤ 2)) using 1
  congr 2
  ext e
  simp

/-- The positive spatial weight is absorbed by a size reserve and
weighted edge norms after decreasing its exponent. `internal` is the
linear-size budget of the nearest-neighbor support trees; `legs` is the
sum of contraction and external-leg stretched lengths. -/
theorem firstTreeSpatialWeight_absorption (S : Finset FieldOccurrence)
    (a v edgeExponent C size internal legs : ℝ)
    (ha : 0 ≤ a) (hsize : 0 ≤ size) (hlegs : 0 ≤ legs)
    (hcover : anchoredTreeLength S ≤ 2*(internal+legs))
    (hinternal : internal ≤ C*size) (hreserve : 2*a*C ≤ v)
    (hedge : 2*a ≤ edgeExponent) :
    Real.exp (a*anchoredTreeLength S) ≤
      Real.exp (v*size) * Real.exp (edgeExponent*legs) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hcover ha
  have h₂ := mul_le_mul_of_nonneg_left hinternal (show 0 ≤ 2*a by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hreserve hsize
  have h₄ := mul_le_mul_of_nonneg_right hedge hlegs
  nlinarith

end TiltedIsing.Impl.RG
