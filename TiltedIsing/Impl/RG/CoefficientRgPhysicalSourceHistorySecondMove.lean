-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryOrdinarySum
import Mathlib.Tactic

/-! # The selected white-row product after a selected black move -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- When both marked legs are selected, the first moved endpoint lies on a
different edge of the rooted tree. The second selected difference keeps
its own axis row and the first line becomes an ordinary row with a shifted
anchor. This uses the original marked child's diameter
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGSelectedHistory_afterSelectedMove_weighted_product_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v moved : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let l i := ((z (b i)).1, if i = moved then source else (z (b i)).2)
    let m i := z (w i)
    let t i := x.val i.val - x.val (P i)
    let shift i := if i = moved then
      source - (jetKernelOneStepRelativeOccurrence a pivot y (b i)).2 else 0
    let d := (m v).2 - source
    a.owner (b moved) = root →
    a.owner (w v) = root →
    jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
      (s ^ 2 * ‖g.value (l v) ((m v).1, source) - g.value (l v) (m v)‖) *
      (∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (l i) (m i)‖) ≤
      ((∏ i, if i = root then jetPositionWeight κ s
        (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2)) *
        sourceRGSelectedAxisRow g κ s
          (jetKernelOneStepParentEndpoints a h root pivot y v (t v)) false d) *
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepParentRow a g.value κ s root pivot h y i
        (t i - shift i) := by
  intro G P z b w l m t shift d hm hv
  let X := sourceRGMarkedChildSites a z root source
  let L i := if a.owner (b i) = i.val then (m i).2 else (l i).2
  let R i := if a.owner (b i) = i.val then (l i).2 else (m i).2
  have hne : v ≠ moved := (sourceRGMarkedParentLines_ne a h root moved v hm hv).symm
  have hn (i : {i : Fin (r + 1) // i ≠ root}) : P i ≠ i.val :=
    (renormalizedAnchorParent_adj G (wickSpanningTrees_isTree h.1.property).connected
      root i).ne.symm
  have hown (i : {i : Fin (r + 1) // i ≠ root}) :
      (a.owner (b i) = i.val ∧ a.owner (w i) = P i) ∨
      (a.owner (b i) = P i ∧ a.owner (w i) = i.val) :=
    jetKernelOneStep_parent_slot_owners a h root i
  have hs' : rgIntegerDisplacement source ∈ X root := Or.inr ⟨rfl, rfl⟩
  have hmem (j : Fin (q + q + n)) : rgIntegerDisplacement (z j).2 ∈ X (a.owner j) :=
    Or.inl ⟨j, rfl, rfl⟩
  have hBlack (i : {i : Fin (r + 1) // i ≠ root}) :
      rgIntegerDisplacement (l i).2 ∈ X (a.owner (b i)) := by
    by_cases hi : i = moved
    · subst i
      simpa only [l, ite_true, hm] using hs'
    · simpa only [l, ite_eq_right hi] using hmem (b i)
  have hL (i : {i : Fin (r + 1) // i ≠ root}) : rgIntegerDisplacement (L i) ∈ X (P i) := by
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, _⟩
    · simpa only [L, hb, ite_true, m, hw] using hmem (w i)
    · simpa only [L, hb, ite_eq_right (hn i)] using hBlack i
  have hR (i : {i : Fin (r + 1) // i ≠ root}) : rgIntegerDisplacement (R i) ∈ X i.val := by
    rcases hown i with ⟨hb, _⟩ | ⟨hb, hw⟩
    · simpa only [R, hb, ite_true] using hBlack i
    · simpa only [R, hb, ite_eq_right (hn i), m, hw] using hmem (w i)
  have hX (i : Fin (r + 1)) : Bornology.IsBounded (X i) := by
    apply ((Set.finite_range (fun j => rgIntegerDisplacement (z j).2)).union
      (Set.finite_singleton (rgIntegerDisplacement source))).isBounded.subset
    rintro t' (⟨j, _, rfl⟩ | ⟨_, rfl⟩)
    · exact Or.inl (Set.mem_range_self _)
    · exact Or.inr rfl
  have hh : a.owner (b v) = v.val ∧ P v = root := by
    rcases hown v with ⟨hb, hw⟩ | ⟨_, hw⟩
    · exact ⟨hb, hw.symm.trans hv⟩
    · exact (v.property (hw.symm.trans hv)).elim
  have hshift :=
    sourceRGSelectedAxisRow_weighted_sub_le_forward g G
      (wickSpanningTrees_isTree h.1.property).connected root X hX L R hL hR v hh.2
      source hs' (l v).1 (m v).1 false κ s hκ hs
  have hrow : sourceRGSelectedAxisRow g κ s (l v, m v) false d =
      sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v (t v)) false d := by
    rw [sourceRGSelectedAxisRow_eq_spatialEquiv g a κ s root pivot h y x v false d]
    simp only [l, m, ite_eq_right hne, Prod.mk.eta]
    rfl
  have hline (i : {i : Fin (r + 1) // i ≠ root}) :
      jetKernelOneStepLineWeight κ s (L i - R i) =
        jetKernelOneStepLineWeight κ s ((l i).2 - (m i).2) := by
    by_cases hi : a.owner (b i) = i.val
    · simp only [L, R, hi, ite_true, ← neg_sub ((l i).2), jetKernelOneStepLineWeight_neg]
    · simp only [L, R, hi, ite_false]
  dsimp only at hshift
  have hgeom :
      Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) *
        (s ^ 2 * ‖g.value (l v) ((m v).1, source) - g.value (l v) (m v)‖) ≤
      ((∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ i ∈ Finset.univ.erase v,
          jetKernelOneStepLineWeight κ s ((l i).2 - (m i).2)) *
        sourceRGSelectedAxisRow g κ s
          (jetKernelOneStepParentEndpoints a h root pivot y v (t v)) false d := by
    simp only [hline] at hshift
    have hLv : L v = (m v).2 := by simp only [L, hh.1, ite_true]
    have hRv : R v = (l v).2 := by simp only [R, hh.1, ite_true]
    simpa only [Bool.false_eq_true, ite_false, hLv, hRv, Prod.mk.eta, ← hrow] using hshift
  have hweight (i : Fin (r + 1)) :
      Real.exp (κ * Real.sqrt (s * Metric.diam (X i))) =
        if i = root then jetPositionWeight κ s (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2) :=
    sourceRGMarkedChildSites_weight_eq a root pivot y x source κ s i
  simp only [hweight] at hgeom
  have hrest :
      (∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (l i) (m i)‖) *
        (∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s ((l i).2 - (m i).2)) =
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepParentRow a g.value κ s root pivot h y i
        (t i - shift i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_assoc]
    by_cases hi : i = moved
    · subst i
      have hc : a.owner (b moved) ≠ moved.val := fun he => moved.property (he.symm.trans hm)
      have hp : P moved = root := by
        rcases hown moved with ⟨he, _⟩ | ⟨he, _⟩
        · exact (hc he).elim
        · exact he.symm.trans hm
      have hcb : a.owner (jetKernelOneStepParentBlackSlot a h root moved) ≠ moved.val := hc
      simpa only [l, m, shift, ite_true, hcb, decide_false, Bool.false_eq_true, ite_false,
        Prod.mk.eta] using sourceRGParentRow_moveRoot_eq_shift g a h root pivot y x moved source κ s hp
    · simpa only [l, m, shift, ite_eq_right hi, Prod.mk.eta, sub_zero] using
        (jetKernelOneStepParentRow_eq a g.value g.translate κ s root pivot h y x i).symm
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (sourceRGMarkedChildSites_output_weight_le a z root source κ s hκ hs)
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans hgeom)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans_eq ?_
  rw [← hrest]
  ring

end TiltedIsing.Impl.RG
