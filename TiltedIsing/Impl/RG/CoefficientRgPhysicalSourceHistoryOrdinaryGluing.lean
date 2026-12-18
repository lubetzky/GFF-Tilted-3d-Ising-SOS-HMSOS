-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryShiftedSum
import Mathlib.Tactic

/-! # Ordinary tree-row gluing after the marked moves -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- A moved parent endpoint can be any site of that parent child set,
including the source site on the marked root. The selected lines still
control the original retained output diameter. This is the ordinary
row product in the residual and retained-phase terms (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrdinaryHistory_weighted_product_le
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
    jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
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
    ((sourceRGMarkedChildSites_output_weight_le a z root source κ s hκ hs).trans hgeom)
    hn).trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by ring

/-- At an edge incident to the marked root, moving the parent's physical
field to the source is exactly a translation of the parent row. The
translation depends only on the marked relative coordinates, because the
parent is the fixed zero anchor. -/
theorem sourceRGParentRow_moveRoot_eq_shift
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ) (κ s : ℝ) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let childBlack := decide (a.owner b = v.val)
    let parent := if childBlack then w else b
    let d := source - (jetKernelOneStepRelativeOccurrence a pivot y parent).2
    let l := ((z b).1, if childBlack then (z b).2 else source)
    let m := ((z w).1, if childBlack then source else (z w).2)
    P v = root →
      s ^ 2 * (‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2)) =
        jetKernelOneStepParentRow a g.value κ s root pivot h y v (x.val v.val - x.val (P v) - d) := by
  intro G P z b w childBlack parent d l m hv
  have ho : (a.owner b = v.val ∧ a.owner w = P v) ∨
      (a.owner b = P v ∧ a.owner w = v.val) := jetKernelOneStep_parent_slot_owners a h root v
  have hx : x.val (P v) = 0 := (congrArg x.val hv).trans x.property
  let B := jetKernelOneStepRelativeOccurrence a pivot y b
  let W := jetKernelOneStepRelativeOccurrence a pivot y w
  have hb : z b = (B.1, B.2 + x.val (a.owner b)) :=
    jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x b
  have hw : z w = (W.1, W.2 + x.val (a.owner w)) :=
    jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x w
  have hr := sourceRGParentRow_moveParent_eq_shift g a h root pivot y v
    (x.val v.val - x.val (P v)) d κ s
  let cost (l m : JetLeg × (ℤ × ℤ)) := s ^ 2 *
    (‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2))
  let t := x.val v.val - x.val (P v)
  let bz := B.2 + if a.owner b = v.val then t else 0
  let wz := W.2 + if a.owner b = v.val then 0 else t
  change cost (B.1, if childBlack then bz else bz + d)
    (W.1, if childBlack then wz + d else wz) = _ at hr
  change cost l m = _
  rw [← hr]
  rcases ho with ⟨hoB, hoW⟩ | ⟨hoB, hoW⟩
  · have hd : d = source - W.2 := by simp [d, parent, childBlack, hoB, W]
    have he : W.2 + d = source := by rw [hd]; abel
    have hl : l = (B.1, B.2 + x.val v.val) := by
      simp only [l, childBlack, hoB, decide_true, ite_true, hb]
    have hm : m = (W.1, source) := by
      simp only [m, childBlack, hoB, decide_true, ite_true, hw]
    rw [hl, hm]
    simp only [childBlack, bz, wz, hoB, decide_true, ite_true, t, hx, sub_zero, add_zero, he]
  · have hn : a.owner b ≠ v.val := by rw [hoB, hv]; exact Ne.symm v.property
    have hd : d = source - B.2 := by simp [d, parent, childBlack, hn, B]
    have he : B.2 + d = source := by rw [hd]; abel
    have hl : l = (B.1, source) := by
      simp only [l, childBlack, hn, decide_false, Bool.false_eq_true, ite_false, hb]
    have hm : m = (W.1, W.2 + x.val v.val) := by
      simp only [m, childBlack, hn, decide_false, Bool.false_eq_true, ite_false, hw, hoW]
    rw [hl, hm]
    simp only [childBlack, bz, wz, hn, decide_false, Bool.false_eq_true, ite_false,
      t, hx, sub_zero, add_zero, he]

/-- The retained output times the selected covariance product uses ordinary
rows with a single translated anchor if the black mark has already moved
on a tree line. A residual black move leaves this product unchanged and
uses the same estimate with no selected line (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrdinaryHistory_afterSelectedMove_weighted_le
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
    let l i := ((z (b i)).1, if moved = some i then source else (z (b i)).2)
    let shift i := if moved = some i then
      source - (jetKernelOneStepRelativeOccurrence a pivot y (b i)).2 else 0
    (∀ i, moved = some i → a.owner (b i) = root) →
    jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
      (∏ i, s ^ 2 * ‖g.value (l i) (z (w i))‖) ≤
      (∏ i, if i = root then jetPositionWeight κ s
        (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2)) *
      ∏ i, jetKernelOneStepParentRow a g.value κ s root pivot h y i
        (x.val i.val - x.val (P i) - shift i) := by
  intro G P z b w l shift hm
  let X := sourceRGMarkedChildSites a z root source
  have hmem (j : Fin (q + q + n)) : rgIntegerDisplacement (z j).2 ∈ X (a.owner j) :=
    Or.inl ⟨j, rfl, rfl⟩
  have hsource : rgIntegerDisplacement source ∈ X root := Or.inr ⟨rfl, rfl⟩
  have hown (i : {i : Fin (r + 1) // i ≠ root}) :
      (a.owner (b i) = i.val ∧ a.owner (w i) = P i) ∨
      (a.owner (b i) = P i ∧ a.owner (w i) = i.val) :=
    jetKernelOneStep_parent_slot_owners a h root i
  have hBlack (i : {i : Fin (r + 1) // i ≠ root}) :
      rgIntegerDisplacement (l i).2 ∈ X (a.owner (b i)) := by
    by_cases hi : moved = some i
    · simpa only [l, ite_eq_left hi, hm i hi] using hsource
    · simpa only [l, ite_eq_right hi] using hmem (b i)
  have hn (i : {i : Fin (r + 1) // i ≠ root}) : P i ≠ i.val :=
    (renormalizedAnchorParent_adj G (wickSpanningTrees_isTree h.1.property).connected
      root i).ne.symm
  have hbound := sourceRGOrdinaryHistory_weighted_product_le g a h root pivot y x
    source κ s hκ hs l (fun i => z (w i))
  dsimp only at hbound
  refine (hbound (fun i => ?_) (fun i => ?_)).trans_eq ?_
  · change rgIntegerDisplacement (if a.owner (b i) = i.val then (z (w i)).2 else (l i).2) ∈ X (P i)
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · simpa only [hb, ite_true, hw] using hmem (w i)
    · rw [hb, ite_eq_right (hn i)]
      simpa only [hb] using hBlack i
  · change rgIntegerDisplacement (if a.owner (b i) = i.val then (l i).2 else (z (w i)).2) ∈ X i.val
    rcases hown i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · simpa only [hb, ite_true] using hBlack i
    · have hc : a.owner (b i) ≠ i.val := fun he => hn i (hb.symm.trans he)
      simpa only [hc, ite_false, hw] using hmem (w i)
  · congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : moved = some i
    · have hb := hm i hi
      have hc : a.owner (b i) ≠ i.val := fun he => i.property (he.symm.trans hb)
      have hp : P i = root := by
        rcases hown i with ⟨he, _⟩ | ⟨he, _⟩
        · exact (hc he).elim
        · exact he.symm.trans hb
      have hc' : a.owner (jetKernelOneStepParentBlackSlot a h root i) ≠ i.val := hc
      simpa only [l, shift, ite_eq_left hi, hc', decide_false, Bool.false_eq_true, ite_false,
        Prod.mk.eta] using sourceRGParentRow_moveRoot_eq_shift g a h root pivot y x i source κ s hp
    · simpa only [l, shift, ite_eq_right hi, Prod.mk.eta, sub_zero] using
        (jetKernelOneStepParentRow_eq a g.value g.translate κ s root pivot h y x i).symm

/-- The full selected covariance product in the residual and retained-phase
part of the BBF budget equals its product in the parent order. The
identity holds for the original arrays and for the arrays after moving a
contracted occurrence (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryCovarianceProduct_eq_parentProduct
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (s : ℝ) :
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l =>
      g.value (z (Fin.castAdd n (Fin.castAdd q k))) (z (Fin.castAdd n (Fin.natAdd q l)))
    (s ^ 2) ^ r * ‖contractionCovarianceProduct C h.2.val‖ =
      ∏ i, s ^ 2 * ‖g.value (z (b i)) (z (w i))‖ := by
  intro b w C
  let e := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  have hc : Fintype.card {i : Fin (r + 1) // i ≠ root} = r := by
    rw [Fintype.card_subtype_compl (fun i : Fin (r + 1) => i = root)]
    simp
  have he : h.1.val.toList.length = r := (Fintype.card_fin _).symm.trans
    ((Fintype.card_congr e).symm.trans hc)
  have hp := jetKernelOneStep_parent_row_product h.1.val h.1.property root h.2.val C
    (fun _ => s ^ 2)
  have hpow : (∏ _k : Fin h.1.val.toList.length, s ^ 2) = (s ^ 2) ^ r := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, he]
  rw [hpow] at hp
  rw [mul_comm]
  refine hp.trans ?_
  exact Finset.prod_congr rfl fun i _ => mul_comm _ _

end TiltedIsing.Impl.RG
