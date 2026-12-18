-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDisplacementPath
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredGluing
import Mathlib.Tactic

/-! # Spatial gluing along a moved selected line -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Inserting an intermediate point of a selected line into the marked
root child preserves its original diameter. The output can retain any
of the original field sites. Every selected edge is charged at its actual
length, including the edge with the moved parent endpoint
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceSelectedLine_weight_connected_tree
    {r : ℕ} (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (X : Fin (r + 1) → Set (ℝ × ℝ)) (hX : ∀ i, Bornology.IsBounded (X i))
    (a b : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ)
    (ha : ∀ v, a v ∈ X (renormalizedAnchorParent G hc root v))
    (hb : ∀ v, b v ∈ X v.val)
    (v : {v : Fin (r + 1) // v ≠ root})
    (hv : renormalizedAnchorParent G hc root v = root)
    {u z : ℝ × ℝ} (hu : u ∈ X root)
    (hz : z ∈ Set.uIcc u.1 (a v).1 ×ˢ Set.uIcc u.2 (a v).2)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
      ∏ i, Real.exp (κ * Real.sqrt (s * dist (Function.update a v z i) (b i))) := by
  classical
  let Y := Function.update X root (insert z (X root))
  have hsub (i : Fin (r + 1)) : X i ⊆ Y i := by
    by_cases hi : i = root
    · subst i
      simpa only [Y, Function.update_self] using Set.subset_insert z (X root)
    · simpa only [Y, Function.update_of_ne hi] using (Set.Subset.rfl : X i ⊆ X i)
  have hbounded (i : Fin (r + 1)) : Bornology.IsBounded (Y i) := by
    by_cases hi : i = root
    · subst i
      simpa only [Y, Function.update_self] using (hX root).insert z
    · simpa only [Y, Function.update_of_ne hi] using hX i
  have hdiam (i : Fin (r + 1)) : Metric.diam (Y i) = Metric.diam (X i) := by
    by_cases hi : i = root
    · subst i
      have hav : a v ∈ X root := by simpa only [hv] using ha v
      simpa only [Y, Function.update_self] using
        sourceDisplacementBox_diam_insert (hX root) hu hav hz
    · simp only [Y, Function.update_of_ne hi]
  have ha' (i : {v : Fin (r + 1) // v ≠ root}) :
      Function.update a v z i ∈ Y (renormalizedAnchorParent G hc root i) := by
    by_cases hi : i = v
    · subst i
      simp [Y, hv]
    · rw [Function.update_of_ne hi]
      exact hsub _ (ha i)
  have hdom : Metric.diam (⋃ i, X i) ≤ Metric.diam (⋃ i, Y i) :=
    Metric.diam_mono (Set.iUnion_mono hsub) (Bornology.isBounded_iUnion.mpr hbounded)
  have hglue := jetKernelOneStep_weight_connected_tree G hc root Y (Function.update a v z) b
    ha' (fun i => hsub _ (hb i)) κ s hκ hs
  simp only [hdiam] at hglue
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdom hs)) hκ)).trans hglue

end TiltedIsing.Impl.RG
