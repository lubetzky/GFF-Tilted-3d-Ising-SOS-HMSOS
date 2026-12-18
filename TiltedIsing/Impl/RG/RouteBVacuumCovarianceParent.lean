-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBParentChannel

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Tactic

/-! # The fresh scalar covariance marks in rooted coordinates -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem parentLine_product_le_relative
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (F : {v : Fin (r + 1) // v ≠ root} → (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (hF : ∀ v t l m, F v (l.1, l.2 + t) (m.1, m.2 + t) = F v l m) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let B v := z (jetKernelOneStepParentBlackSlot a h root v)
    let W v := z (jetKernelOneStepParentWhiteSlot a h root v)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    (∏ v, ‖F v (B v) (W v)‖ * Real.exp (κ * conditionalRGScaledEdgeLength s (B v).2 (W v).2)) ≤
      ∏ v, let t := x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected root v)
        let E := jetKernelOneStepParentEndpoints a h root pivot y v t
        ‖F v E.1 E.2‖ * jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2) := by
  intro z B W G
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) fun v _ => ?_
  let t := x.val v.val - x.val (renormalizedAnchorParent G
    (wickSpanningTrees_isTree h.1.property).connected root v)
  let E := jetKernelOneStepParentEndpoints a h root pivot y v t
  let rate := κ * Real.sqrt (Real.sqrt 2)
  have he := jetKernelOneStepParentRow_eq a (F v) (hF v) rate s root pivot h y x v
  have hr : ‖F v E.1 E.2‖ * jetKernelOneStepLineWeight rate s (E.1.2 - E.2.2) =
      ‖F v (B v) (W v)‖ * jetKernelOneStepLineWeight rate s ((B v).2 - (W v).2) :=
    mul_left_cancel₀ (pow_ne_zero 2 hs.ne') he
  change ‖F v (B v) (W v)‖ * Real.exp (κ * conditionalRGScaledEdgeLength s (B v).2 (W v).2) ≤
    ‖F v E.1 E.2‖ * jetKernelOneStepLineWeight rate s (E.1.2 - E.2.2)
  rw [hr]
  exact mul_le_mul_of_nonneg_left (sourceWickEdgeWeight_le_lineWeight κ s hκ hs.le _ _) (norm_nonneg _)

/-- In the fresh line-marked scalar row, keep the actual scalar normalizer
and expose the parent lines at their rooted displacements. The selected
line is the paired difference. All later lines and the residual Gram
factor use the old covariance. -/
theorem packet9_vacuumParent_lineBirth_le_relativeRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin h.1.val.toList.length)
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ κWide c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.toPrimitive.paired j) κWide c₁ cΓ M) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let q := vacuumPairs d
    let s := infraredScale D.shell j
    let L := Item5VacuumRootedLabel.parentOrientations old j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    let row v t :=
      let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v t
      let C (g : JetKernelOneStepPairingData D.p) :=
        sineWickCovariance g.value (wickSineAxis L (B (bi (key v))))
          (wickSineAxis L (W (wi (key v)))) (α (B (bi (key v))), E.1.2) (α (W (wi (key v))), E.2.2)
      let f := C (X.toPrimitive.paired j)
      let g := C (Y.toPrimitive.paired j)
      ‖(if key v = k then g - f else if key v < k then g else f)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))
    let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))
    Item5VacuumRootedLabel.parentMass old new j d u ⟨owner, ⟨h, c, .inr (.inl k)⟩, z, x⟩ κ ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal (((cΓ * s) ^ (q - h.1.val.toList.length) *
          ((∏ i, f (contractionResidualBlack h.2.val i)) *
            ∏ i, g (contractionResidualWhite h.2.val i))) *
          ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro old new q s L α B W bi wi key G row f g
  let pos := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d.family (owner 0)
    d.vacuumPivot).symm (fun i => (z i).1, x)).val
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin q, wickSineAxis L (B i) = none) ∧ (∀ i : Fin q, wickSineAxis L (W i) = none) :=
    (Item5VacuumRootedLabel.parentOrientations_none_of_selected old j d owner z c hc).imp_right
      fun hn => by
        have hL (i : Fin (r + 1)) : L i = none := hn i
        exact ⟨fun i => by simp only [wickSineAxis, hL, Option.bind_none],
          fun i => by simp only [wickSineAxis, hL, Option.bind_none]⟩
  let C (g' : JetKernelOneStepPairingData D.p) : Matrix (Fin q) (Fin q) ℂ :=
    fun i a => sineWickCovariance g'.value (wickSineAxis L (B i)) (wickSineAxis L (W a))
      (α (B i), (pos (B i)).2) (α (W a), (pos (W a)).2)
  have hOld : old.paired j = X.toPrimitive.paired j := ite_eq_right (Nat.lt_irrefl j)
  have hNew : new.paired j = Y.toPrimitive.paired j := ite_eq_left (Nat.lt_succ_self j)
  rw [Item5VacuumRootedLabel.parentMass_eq_integrated]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  change ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    item5WickMarkCovarianceFactor d.family h t (C (old.paired j)) (C (new.paired j)) (.inr (.inl k))‖ * _ ≤ _
  rw [hOld, hNew]
  have hrow := packet9_centeredLineBirth_weightedParent_le j (κ := κ) hΓ hg d.family h (owner 0)
    (wickSineAxis L ∘ B) (wickSineAxis L ∘ W)
    (fun i => (α (B i), (pos (B i)).2)) (fun i => (α (W i), (pos (W i)).2))
    haxes (C (Y.toPrimitive.paired j)) k
  let Q (g' : JetKernelOneStepPairingData D.p) v :=
    sineWickCovariance g'.value (wickSineAxis L (B (bi (key v)))) (wickSineAxis L (W (wi (key v))))
  let F v l m :=
    if key v = k then Q (Y.toPrimitive.paired j) v l m - Q (X.toPrimitive.paired j) v l m
    else if key v < k then Q (Y.toPrimitive.paired j) v l m else Q (X.toPrimitive.paired j) v l m
  have hTranslate v t l m : F v (l.1, l.2 + t) (m.1, m.2 + t) = F v l m := by
    have hX := sineWickCovariance_translate (X.toPrimitive.paired j).value
      (X.toPrimitive.paired j).translate (wickSineAxis L (B (bi (key v))))
      (wickSineAxis L (W (wi (key v)))) t l m
    have hY := sineWickCovariance_translate (Y.toPrimitive.paired j).value
      (Y.toPrimitive.paired j).translate (wickSineAxis L (B (bi (key v))))
      (wickSineAxis L (W (wi (key v)))) t l m
    unfold F Q
    rw [hX, hY]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hleg (a : Option (Fin 2)) (b : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s a b := by
    cases a <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hprice : 0 ≤ (cΓ * s) ^ (q - h.1.val.toList.length) *
      ((∏ i, f (contractionResidualBlack h.2.val i)) *
        ∏ i, g (contractionResidualWhite h.2.val i)) := by
    exact mul_nonneg (by positivity)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => hleg ..) (Finset.prod_nonneg fun _ _ => hleg ..))
  have hRel := parentLine_product_le_relative d.family h (owner 0) d.vacuumPivot
    (fun i => (z i).1) x hκ hs F hTranslate
  have hmul := mul_le_mul_of_nonneg_left hRel hprice
  refine hrow.trans ?_
  simpa only [F, Q, C, pos, α, B, W, s, q, G, row, key, bi, wi, Function.comp_apply, vacuumPairs,
    jetKernelOneStepSpatialEquiv_symm_occurrence, jetKernelOneStepParentBlackSlot,
    jetKernelOneStepParentWhiteSlot, jetKernelOneStepParentEndpoints] using hmul

/-- Sum the fresh residual-entry marks in the original scalar parent at
fixed child placements. The parent lines all retain the new covariance
and remain available for the pinned test sum. -/
theorem packet9_vacuumParent_cofactorBirth_le_relativeRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) {k : ℕ}
    (hr : k + 1 = vacuumPairs d - h.1.val.toList.length)
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ κWide c₁ cΓ M changeCost : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hd : 0 ≤ changeCost)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M changeCost)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let q := vacuumPairs d
    let s := infraredScale D.shell j
    let L := Item5VacuumRootedLabel.parentOrientations old j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    let row v t :=
      let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v t
      let C (g : JetKernelOneStepPairingData D.p) :=
        sineWickCovariance g.value (wickSineAxis L (B (bi (key v))))
          (wickSineAxis L (W (wi (key v)))) (α (B (bi (key v))), E.1.2) (α (W (wi (key v))), E.2.2)
      ‖C (Y.toPrimitive.paired j)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))
    let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))
    let e := finCongr hr
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let rel := (‖1 + (Y.history j).2‖ * changeCost + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    (∑ b : Fin (k + 1), ∑ w : Fin (k + 1),
      Item5VacuumRootedLabel.parentMass old new j d u ⟨owner, ⟨h, c, .inr (.inr (e b, e w))⟩, z, x⟩ κ) ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k *
          ((∏ i : Fin (k + 1), f (contractionResidualBlack h.2.val (e i))) *
            ∏ i : Fin (k + 1), g (contractionResidualWhite h.2.val (e i))))) *
          ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro old new q s L α B W bi wi key G row f g e ζ rel
  let pos := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d.family (owner 0)
    d.vacuumPivot).symm (fun i => (z i).1, x)).val
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin q, wickSineAxis L (B i) = none) ∧ (∀ i : Fin q, wickSineAxis L (W i) = none) :=
    (Item5VacuumRootedLabel.parentOrientations_none_of_selected old j d owner z c hc).imp_right
      fun hn => by
        have hL (i : Fin (r + 1)) : L i = none := hn i
        exact ⟨fun i => by simp only [wickSineAxis, hL, Option.bind_none],
          fun i => by simp only [wickSineAxis, hL, Option.bind_none]⟩
  let C (g' : JetKernelOneStepPairingData D.p) : Matrix (Fin q) (Fin q) ℂ :=
    fun i a => sineWickCovariance g'.value (wickSineAxis L (B i)) (wickSineAxis L (W a))
      (α (B i), (pos (B i)).2) (α (W a), (pos (W a)).2)
  have hOld : old.paired j = X.toPrimitive.paired j := ite_eq_right (Nat.lt_irrefl j)
  have hNew : new.paired j = Y.toPrimitive.paired j := ite_eq_left (Nat.lt_succ_self j)
  let power := ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ pos) i).1 (wickLineSites h.2.val (Prod.snd ∘ pos) i).2)
  let entry (b w : Fin (k + 1)) := ‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    item5WickMarkCovarianceFactor d.family h t (C (X.toPrimitive.paired j))
      (C (Y.toPrimitive.paired j)) (.inr (.inr (e b, e w)))‖
  have heq (b w : Fin (k + 1)) :
      Item5VacuumRootedLabel.parentMass old new j d u ⟨owner, ⟨h, c, .inr (.inr (e b, e w))⟩, z, x⟩ κ =
        ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal (entry b w * power) := by
    rw [Item5VacuumRootedLabel.parentMass_eq_integrated]
    change _ * ENNReal.ofReal (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor d.family h t (C (old.paired j)) (C (new.paired j))
        (.inr (.inr (e b, e w)))‖ * power) = _
    rw [hOld, hNew]
  simp only [heq, ← Finset.mul_sum]
  apply mul_le_mul_right
  have hEntry (b w : Fin (k + 1)) : 0 ≤ entry b w * power :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  have hsum (b : Fin (k + 1)) :
      (∑ w, ENNReal.ofReal (entry b w * power)) = ENNReal.ofReal (∑ w, entry b w * power) :=
    (ENNReal.ofReal_sum_of_nonneg (fun w _ => hEntry b w)).symm
  simp only [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg fun w _ => hEntry b w)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [← Finset.sum_mul]
  have hrow := packet9_centeredCofactorBirth_weightedParent_le X Y j (κ := κ)
    hX hY hXY hζX hζY hM hΓ d.family h (owner 0) (wickSineAxis L ∘ B) (wickSineAxis L ∘ W)
    (fun i => (α (B i), (pos (B i)).2)) (fun i => (α (W i), (pos (W i)).2)) haxes hr
  let F v := sineWickCovariance (Y.toPrimitive.paired j).value
    (wickSineAxis L (B (bi (key v)))) (wickSineAxis L (W (wi (key v))))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hleg (a : Option (Fin 2)) (b : JetLeg) : 0 ≤ item5CenteredLegCost (M * s) s a b := by
    cases a <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hprice : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k *
      ((∏ i : Fin (k + 1), f (contractionResidualBlack h.2.val (e i))) *
        ∏ i : Fin (k + 1), g (contractionResidualWhite h.2.val (e i)))) := by
    have hrel : 0 ≤ rel := by unfold rel; positivity
    have hz : 0 ≤ ζ := (norm_nonneg _).trans (le_max_left ..)
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => hleg ..) (Finset.prod_nonneg fun _ _ => hleg ..)))
  have hRel := parentLine_product_le_relative d.family h (owner 0) d.vacuumPivot
    (fun i => (z i).1) x hκ hs F fun v =>
      sineWickCovariance_translate (Y.toPrimitive.paired j).value (Y.toPrimitive.paired j).translate _ _
  have hmul := mul_le_mul_of_nonneg_left hRel hprice
  refine hrow.trans ?_
  simpa only [F, C, pos, α, B, W, s, q, G, row, key, bi, wi, Function.comp_apply, vacuumPairs,
    jetKernelOneStepSpatialEquiv_symm_occurrence, jetKernelOneStepParentBlackSlot,
    jetKernelOneStepParentWhiteSlot, jetKernelOneStepParentEndpoints] using hmul

/-- The marked difference on a rooted tree edge has both parent-pivot
bounds at the running scale, with the same single activity factor.
This permits the mark to lie on a sourced pin or an integrated pivot. -/
theorem packet9_relativePairedParentRow_mixedBounds
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ κWide c₁ cΓ M d θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M d)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root})
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let l := jetKernelOneStepRelativeOccurrence a pivot y b
    let m := jetKernelOneStepRelativeOccurrence a pivot y w
    let p := item5CenteredLegCost (M * s) s α l.1
    let q := item5CenteredLegCost (M * s) s β m.1
    let activity := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
    let row t :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v t
      ‖sineWickCovariance (Y.toPrimitive.paired j).value α β E.1 E.2 -
        sineWickCovariance (X.toPrimitive.paired j).value α β E.1 E.2‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)
    (Summable row ∧ (∑' t, row t) ≤ activity * ((c₁ / s) * p * q)) ∧
      ∀ t, row t ≤ activity * (((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ) := by
  intro s b w l m p q activity row
  let E := jetKernelOneStepParentEndpoints a h root pivot y v
  let F (rate : ℝ) t :=
    ‖sineWickCovariance (Y.toPrimitive.paired j).value α β (E t).1 (E t).2 -
      sineWickCovariance (X.toPrimitive.paired j).value α β (E t).1 (E t).2‖ *
      jetKernelOneStepLineWeight rate s ((E t).1.2 - (E t).2.2)
  have hF (rate : ℝ) (t : Pt) : 0 ≤ F rate t :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hmono {a b : ℝ} (hab : a ≤ b) (t : Pt) : F a t ≤ F b t := by
    unfold F jetKernelOneStepLineWeight
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hwide : κ ≤ κWide := hκ.trans (by nlinarith only [mul_le_mul_of_nonneg_right hθ' hWide])
  have hPair :
      (Summable (F κWide) ∧ (∑' t, F κWide t) ≤ activity * ((c₁ / s) * p * q)) ∧
        ∀ t, F (θ * κWide) t ≤ activity *
          (((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ) := by
    by_cases hBlack : a.owner b = v.val
    · simpa only [F, E, jetKernelOneStepParentEndpoints, b, w, l, m, hBlack, ite_true,
        add_zero, Bool.false_eq_true, ite_false] using
          packet9_pairedParentRow_mixedBounds X Y j hθ hθ' h₁ hΓ hM hd hX hXY α β l.1 m.1 l.2 m.2 false haxes
    · simpa only [F, E, jetKernelOneStepParentEndpoints, b, w, l, m, hBlack, ite_false, add_zero, ite_true] using
          packet9_pairedParentRow_mixedBounds X Y j hθ hθ' h₁ hΓ hM hd hX hXY α β l.1 m.1 l.2 m.2 true haxes
  have hsum : Summable (F κ) := hPair.1.1.of_nonneg_of_le (hF κ) (hmono hwide)
  exact ⟨⟨hsum, (hsum.tsum_le_tsum (hmono hwide) hPair.1.1).trans hPair.1.2⟩,
    fun t => (hmono hκ t).trans (hPair.2 t)⟩

end TiltedIsing.Impl.RG.Weak51
end
