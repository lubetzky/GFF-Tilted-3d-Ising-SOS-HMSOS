-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceParentMajorant
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryGram
import Mathlib.Tactic

/-! # Products of rows in the selected-source bound -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- A selected occurrence owned by the marked root lies on an outgoing parent
line. The original list index identifies exactly which row of the parent
product to replace. -/
theorem sourceRGSelectedParentLine_of_owner
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (k : Fin h.1.val.toList.length) (black : Bool) :
    let v := (jetKernelOneStepParentLineIndex h.1.val h.1.property root).symm k
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    a.owner (if black then b else w) = root →
      renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root v =
        root ∧ decide (a.owner b ≠ v.val) = black := by
  classical
  intro v b w G hroot
  let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root v
  have hn : P ≠ v.val := (renormalizedAnchorParent_adj G
    (wickSpanningTrees_isTree h.1.property).connected root v).ne.symm
  have hown : (a.owner b = v.val ∧ a.owner w = P) ∨
      (a.owner b = P ∧ a.owner w = v.val) :=
    jetKernelOneStep_parent_slot_owners a h root v
  change P = root ∧ _
  cases black
  · change a.owner w = root at hroot
    rcases hown with ⟨hb, hw⟩ | ⟨_, hw⟩
    · exact ⟨hw.symm.trans hroot, by simp [hb]⟩
    · exact (v.property (hw.symm.trans hroot)).elim
  · change a.owner b = root at hroot
    rcases hown with ⟨hb, _⟩ | ⟨hb, _⟩
    · exact (v.property (hb.symm.trans hroot)).elim
    · exact ⟨hb.symm.trans hroot, by simp [hb, hn]⟩

/-- The diameter assembled from the original occurrence owners is exactly
the relative child weight used in the spatial sum. The root anchor is zero
and its source is kept in that child. -/
theorem sourceRGMarkedChildSites_weight_eq
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (source : ℤ × ℤ) (κ s : ℝ) (i : Fin (r + 1)) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    Real.exp (κ * Real.sqrt (s * Metric.diam (sourceRGMarkedChildSites a z root source i))) =
      if i = root then jetPositionWeight κ s (Fin.cons source (fun j => ((y i).val j).2))
      else jetPositionWeight κ s (fun j => ((y i).val j).2) := by
  classical
  intro z
  let f (j : Fin (a.words i).length) := (z ((a.words i).get j)).2
  have hrange : {u | ∃ j, a.owner j = i ∧ rgIntegerDisplacement (z j).2 = u} =
      Set.range (fun j => rgIntegerDisplacement (f j)) := by
    ext u
    constructor
    · rintro ⟨j, rfl, rfl⟩
      exact ⟨a.wordSlot j, by simp only [f, a.get_wordSlot]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(a.words i).get j, a.support _ _ (List.get_mem _ _), rfl⟩
  have hslot (j : Fin (a.words i).length) : f j = ((y i).val j).2 + x.val i :=
    congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x i j)
  unfold sourceRGMarkedChildSites
  rw [hrange]
  by_cases hi : i = root
  · have he : Set.range (fun j => rgIntegerDisplacement (f j)) ∪
        {u | i = root ∧ u = rgIntegerDisplacement source} =
      Set.range (fun j => rgIntegerDisplacement ((Fin.cons source f : Fin ((a.words i).length + 1) → ℤ × ℤ) j)) := by
      ext u
      constructor
      · rintro (⟨j, rfl⟩ | ⟨_, rfl⟩)
        · exact ⟨j.succ, by simp⟩
        · exact ⟨0, by simp⟩
      · rintro ⟨j, rfl⟩
        refine Fin.cases ?_ (fun k => ?_) j
        · exact Or.inr ⟨hi, by simp⟩
        · exact Or.inl ⟨k, by simp⟩
    rw [he, ← jetKernelOneStep_diameter_eq_range, ite_eq_left hi]
    have hz (j : Fin (a.words i).length) : f j = ((y i).val j).2 := by
      rw [hslot, show x.val i = 0 from by rw [hi]; exact x.property, add_zero]
    rw [show f = _ from funext hz]
    rfl
  · have he : {u : ℝ × ℝ | i = root ∧ u = rgIntegerDisplacement source} = ∅ := by
      ext u
      simp [hi]
    rw [he, Set.union_empty, ← jetKernelOneStep_diameter_eq_range, ite_eq_right hi]
    simp only [jetPositionWeight, show f = _ from funext hslot, jetPositionDiameter_translate]



/-- The source-anchored output is a subconfiguration of the child sites.
Hence its weight is bounded by the union weight used for the selected-line
estimate, even if the retained output contains no fields. -/
theorem sourceRGMarkedChildSites_output_weight_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (root : Fin (r + 1)) (source : ℤ × ℤ) (κ s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) ≤
      Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, sourceRGMarkedChildSites a z root source i))) := by
  let output : Fin (n + 1) → ℤ × ℤ :=
    Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)
  let X := sourceRGMarkedChildSites a z root source
  have hsub : Set.range (fun j => rgIntegerDisplacement (output j)) ⊆ ⋃ i, X i := by
    rintro _ ⟨j, rfl⟩
    apply Set.mem_iUnion.mpr
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨root, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨a.owner (Fin.natAdd (q + q) k), Or.inl ⟨_, rfl, rfl⟩⟩
  have hX : Bornology.IsBounded (⋃ i, X i) := by
    apply ((Set.finite_range (fun j => rgIntegerDisplacement (z j).2)).union
      (Set.finite_singleton (rgIntegerDisplacement source))).isBounded.subset
    intro u hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    rcases hi with ⟨j, _, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl (Set.mem_range_self _)
    · exact Or.inr rfl
  have hd := Metric.diam_mono hsub hX
  rw [← jetKernelOneStep_diameter_eq_range] at hd
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)

/-- The pointwise product for a fixed physical history whose designated
selected leg is displaced. Each of the other parent rows includes its
ordinary covariance and its own (s^2) area factor. The marked row instead
uses the axis difference from the marked field slot to the source. -/
theorem sourceRGSelectedAxisRow_history_weighted_product_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let moveBlack := decide (a.owner (b v) ≠ v.val)
    let l := z (b v)
    let m := z (w v)
    let l' := (l.1, if moveBlack then source else l.2)
    let m' := (m.1, if moveBlack then m.2 else source)
    let d := if moveBlack then source - l.2 else m.2 - source
    let t i := x.val i.val - x.val (P i)
    P v = root →
    jetPositionWeight κ s (Fin.cons source (fun j => (z (Fin.natAdd (q + q) j)).2)) *
      (s ^ 2 * ‖g.value l' m' - g.value l m‖) *
      (∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (z (b i)) (z (w i))‖) ≤
      ((∏ i, if i = root then jetPositionWeight κ s
            (Fin.cons source (fun j => ((y i).val j).2))
          else jetPositionWeight κ s (fun j => ((y i).val j).2)) *
        sourceRGSelectedAxisRow g κ s
          (jetKernelOneStepParentEndpoints a h root pivot y v (t v)) moveBlack d) *
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepParentRow a g.value κ s root pivot h y i (t i) := by
  classical
  intro G P z b w moveBlack l m l' m' d t hv
  have hh := sourceRGSelectedAxisRow_history_weighted_sub_le g a h root pivot y x v source κ s hκ hs hv
  dsimp only at hh
  have hrest :
      (∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (z (b i)) (z (w i))‖) *
        (∏ i ∈ Finset.univ.erase v,
          jetKernelOneStepLineWeight κ s ((z (b i)).2 - (z (w i)).2)) =
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepParentRow a g.value κ s root pivot h y i (t i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [jetKernelOneStepParentRow_eq a g.value g.translate κ s root pivot h y x i]
    change _ = s ^ 2 * (‖g.value (z (b i)) (z (w i))‖ * _)
    rw [mul_assoc]
  have hout := sourceRGMarkedChildSites_output_weight_le a z root source κ s hκ hs
  have hchild := sourceRGMarkedChildSites_weight_eq a root pivot y x source κ s
  dsimp only at hchild
  have hpos : 0 ≤ ∏ i ∈ Finset.univ.erase v, s ^ 2 * ‖g.value (z (b i)) (z (w i))‖ :=
    Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hout
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans hh) hpos).trans_eq ?_
  rw [← hrest]
  simp_rw [hchild]
  ring


/-- The signed path displacement is a function of the marked relative
configuration alone. The mark's parent ownership fixes its anchor to zero. -/
theorem sourceRGSelectedAxisDisplacement_eq_markedChild
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v : {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    P v = root →
      (if a.owner b = v.val then (z w).2 - source else source - (z b).2) =
        if a.owner b = v.val then
          (jetKernelOneStepRelativeOccurrence a pivot y w).2 - source
        else source - (jetKernelOneStepRelativeOccurrence a pivot y b).2 := by
  classical
  intro G P b w z hv
  have hown : (a.owner b = v.val ∧ a.owner w = P v) ∨
      (a.owner b = P v ∧ a.owner w = v.val) :=
    jetKernelOneStep_parent_slot_owners a h root v
  have hsite (j : Fin (q + q + n)) (hj : a.owner j = root) :
      (z j).2 = (jetKernelOneStepRelativeOccurrence a pivot y j).2 := by
    have hz := congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x j)
    simpa only [z, hj, x.property, add_zero] using hz
  rcases hown with ⟨hb, hw⟩ | ⟨hb, _⟩
  · simp only [hb, ite_true, hsite w (hw.trans hv)]
  · have hb' : a.owner b = root := hb.trans hv
    have hn : a.owner b ≠ v.val := fun he => v.property (he.symm.trans hb')
    simp only [ite_eq_right hn, hsite b hb']

/-! ## Statement

The selected line is an original Wick edge with its two actual field
slots. If the moved endpoint is owned by the marked root, its edge index
corresponds to a child of that root. The charged row uses the signed
displacement and the physical shell pairing; every other row keeps its
actual selected pair and (s^2) measure factor. The residual shell budget
is independent of the site moves when the jet labels are fixed.
These are fixed-history estimates in the proof of Proposition 5.31 [`prop:source-flow-bound`]. -/

end TiltedIsing.Impl.RG
