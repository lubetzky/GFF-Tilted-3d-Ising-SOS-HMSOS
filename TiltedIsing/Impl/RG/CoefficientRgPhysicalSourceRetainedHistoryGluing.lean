-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryOrdinaryGluing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedWickGeometry
import Mathlib.Tactic

/-! # Gluing the retained sampling row to the selected tree lines -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The full child-union weight that remains after summing the sampled leg
is controlled by the child weights and the selected line weights
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrdinaryHistory_unionWeight_product_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (source : ℤ × ℤ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (l m : {i : Fin (r + 1) // i ≠ root} → JetLeg × (ℤ × ℤ)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let X := sourceRGMarkedChildSites a z root source
    let childBlack (i : {i : Fin (r + 1) // i ≠ root}) :=
      a.owner (jetKernelOneStepParentBlackSlot a h root i) = i.val
    (∀ i, rgIntegerDisplacement (if childBlack i then (m i).2 else (l i).2) ∈ X (P i)) →
    (∀ i, rgIntegerDisplacement (if childBlack i then (l i).2 else (m i).2) ∈ X i.val) →
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) *
      (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) ≤
      (∏ i, if i = root then jetPositionWeight κ s
        (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2)) *
      ∏ i, s ^ 2 * (‖g.value (l i) (m i)‖ *
        jetKernelOneStepLineWeight κ s ((l i).2 - (m i).2)) := by
  intro G P z X childBlack hparent hchild
  let L i := if childBlack i then (m i).2 else (l i).2
  let R i := if childBlack i then (l i).2 else (m i).2
  have hgeom := jetKernelOneStep_weight_connected_tree G
    (wickSpanningTrees_isTree h.1.property).connected root X
    (rgIntegerDisplacement ∘ L) (rgIntegerDisplacement ∘ R) hparent hchild κ s hκ hs
  have hw (i : {i : Fin (r + 1) // i ≠ root}) :
      Real.exp (κ * Real.sqrt (s * dist (rgIntegerDisplacement (L i))
        (rgIntegerDisplacement (R i)))) =
        jetKernelOneStepLineWeight κ s ((l i).2 - (m i).2) := by
    have hdist (v w : ℤ × ℤ) :
        dist (rgIntegerDisplacement v) (rgIntegerDisplacement w) =
          ‖rgIntegerDisplacement (v - w)‖ := by
      rw [dist_eq_norm]
      congr 1
      ext <;> simp [rgIntegerDisplacement]
    simp only [hdist]
    by_cases hi : childBlack i
    · simp only [L, R, hi, ite_true]
      change jetKernelOneStepLineWeight κ s ((m i).2 - (l i).2) = _
      rw [← neg_sub ((l i).2), jetKernelOneStepLineWeight_neg]
    · simp only [L, R, hi, ite_false]
      rfl
  simp only [Function.comp_apply, hw] at hgeom
  have hweight (i : Fin (r + 1)) :
      Real.exp (κ * Real.sqrt (s * Metric.diam (X i))) =
        if i = root then jetPositionWeight κ s (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2) :=
    sourceRGMarkedChildSites_weight_eq a root pivot y x source κ s i
  simp only [hweight] at hgeom
  have hn : 0 ≤ ∏ i, s ^ 2 * ‖g.value (l i) (m i)‖ :=
    Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right
    hgeom
    hn).trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring

/-- When the contracted leg has already been moved to the source on a
selected line, its parent endpoint can be black or white. The union weight
uses the translated parent row on that line. A residual move leaves the
selected rows at their original anchors. -/
theorem sourceRGOrdinaryHistory_afterSelectedMove_unionWeight_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (moved : Option {i : Fin (r + 1) // i ≠ root})
    (source : ℤ × ℤ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let childBlack i := a.owner (b i) = i.val
    let parent i := if childBlack i then w i else b i
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    let shift i := if moved = some i then
      source - (jetKernelOneStepRelativeOccurrence a pivot y (parent i)).2 else 0
    (∀ i, moved = some i → P i = root) →
    Real.exp (κ * Real.sqrt (s * Metric.diam
      (⋃ i, sourceRGMarkedChildSites a z root source i))) *
      (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) ≤
      (∏ i, if i = root then jetPositionWeight κ s
        (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2)) *
      ∏ i, jetKernelOneStepParentRow a g.value κ s root pivot h y i
        (x.val i.val - x.val (P i) - shift i) := by
  intro G P z b w childBlack parent l m shift hm
  let X := sourceRGMarkedChildSites a z root source
  have hmem (j : Fin (q + q + n)) : rgIntegerDisplacement (z j).2 ∈ X (a.owner j) :=
    Or.inl ⟨j, rfl, rfl⟩
  have hsource : rgIntegerDisplacement source ∈ X root := Or.inr ⟨rfl, rfl⟩
  have hown (i : {i : Fin (r + 1) // i ≠ root}) :
      (a.owner (b i) = i.val ∧ a.owner (w i) = P i) ∨
      (a.owner (b i) = P i ∧ a.owner (w i) = i.val) :=
    jetKernelOneStep_parent_slot_owners a h root i
  have hn (i : {i : Fin (r + 1) // i ≠ root}) : P i ≠ i.val :=
    (renormalizedAnchorParent_adj G (wickSpanningTrees_isTree h.1.property).connected
      root i).ne.symm
  have hbound := sourceRGOrdinaryHistory_unionWeight_product_le g a h root pivot y x
    source κ s hκ hs l m
  dsimp only at hbound
  refine (hbound (fun i => ?_) (fun i => ?_)).trans_eq ?_
  · change rgIntegerDisplacement (if childBlack i then (m i).2 else (l i).2) ∈ X (P i)
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · have hc : childBlack i := hb
      by_cases hi : moved = some i
      · simpa only [m, hc, hi, and_self, ite_true, hm i hi] using hsource
      · simpa only [m, hc, hi, false_and, ite_false, ite_true, hw] using hmem (w i)
    · have hc : ¬ childBlack i := fun he => hn i (hb.symm.trans he)
      by_cases hi : moved = some i
      · simpa only [l, hc, hi, not_false_eq_true, and_self, ite_true, ite_false, hm i hi] using hsource
      · simpa only [l, hc, hi, false_and, ite_false, hb] using hmem (b i)
  · change rgIntegerDisplacement (if childBlack i then (l i).2 else (m i).2) ∈ X i.val
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · have hc : childBlack i := hb
      simpa only [l, hc, not_true_eq_false, and_false, ite_true, ite_false, hb] using hmem (b i)
    · have hc : ¬ childBlack i := fun he => hn i (hb.symm.trans he)
      simpa only [m, hc, and_false, ite_false, hw] using hmem (w i)
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : moved = some i
    · have hrow := sourceRGParentRow_moveRoot_eq_shift g a h root pivot y x i source κ s (hm i hi)
      by_cases hc : a.owner (b i) = i.val
      · simpa only [l, m, shift, parent, childBlack, b, w, hi, hc, and_self,
          not_true_eq_false, and_false, decide_true, ite_true, ite_false, Prod.mk.eta] using hrow
      · simpa only [l, m, shift, parent, childBlack, b, w, hi, hc, and_self,
          not_false_eq_true, and_false, decide_false, Bool.false_eq_true, ite_true,
          ite_false, Prod.mk.eta] using hrow
    · simpa only [l, m, shift, hi, false_and, ite_false, Prod.mk.eta, sub_zero] using
        (jetKernelOneStepParentRow_eq a g.value g.translate κ s root pivot h y x i).symm

end TiltedIsing.Impl.RG
