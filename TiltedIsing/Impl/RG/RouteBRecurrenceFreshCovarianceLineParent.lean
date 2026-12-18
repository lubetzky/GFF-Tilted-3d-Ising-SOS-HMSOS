-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceSourcedChild
public import TiltedIsing.Impl.RG.RouteBFieldParent

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceParent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import Mathlib.Tactic

/-! # Relative parent lines at a fresh positive-field covariance mark -/

public section

open Classical MeasureTheory TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- At a line mark, keep the old residual Gram factor and the
chronological line choice at each relative parent displacement. The
selected line carries the actual signed covariance difference. -/
theorem packet9_rootedFieldLineBirth_le_relativeRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin h.1.val.toList.length)
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    {κ b t τ κWide c₁ cΓ M : ℝ} (hκ : 0 ≤ κ + τ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    let s := infraredScale D.shell j
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let H : Hist j := fun i => X.history i.val
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let pos := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let B (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
    let W (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
      (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
    let field (Z : Item5PrimitivePrefix D) v :=
      sineWickCovariance (Z.paired j).value (wickSineAxis L (B (bi (key v))))
        (wickSineAxis L (W (wi (key v))))
    let line v (a b : JetLeg × Pt) :=
      if key v = k then field Y v a b - field X v a b
      else if key v < k then field Y v a b else field X v a b
    let row v u :=
      let E := jetKernelOneStepParentEndpoints a h (owner 0) pivot (fun i => (z i).1) v u
      ‖line v E.1 E.2‖ *
        jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (pos (B i)).1
    let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (pos (W i)).1
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1)) *
      t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)))
    rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inr (.inl k)⟩, z, x⟩ κ b t τ 0 ≤
      ((d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ) *
        ENNReal.ofReal (((cΓ * s) ^ (d.pairs - h.1.val.toList.length) *
          ((∏ i, f (contractionResidualBlack h.2.val i)) *
            ∏ i, g (contractionResidualWhite h.2.val i))) *
          ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro s a α H L pos B W bi wi key G field line row f g A E
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin d.pairs, wickSineAxis L (B i) = none) ∧
      (∀ i : Fin d.pairs, wickSineAxis L (W i) = none) :=
    (inheritedComponent_axes_of_selected d pivot owner c z H (X.source j) α hc).imp_right
      fun hn => by
        have hL (i) : L i = none := hn i
        exact ⟨fun i => by simp only [wickSineAxis, hL, Option.bind_none],
          fun i => by simp only [wickSineAxis, hL, Option.bind_none]⟩
  refine (rootedBranchFactor_eq_integratedCovariance X Y j d pivot π owner h c (.inl k) z x κ τ b t 0).trans_le ?_
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  let C (Z : Item5PrimitivePrefix D) : Matrix (Fin d.pairs) (Fin d.pairs) ℂ := fun i w =>
    sineWickCovariance (Z.paired j).value (wickSineAxis L (B i)) (wickSineAxis L (W w))
      (pos (B i)) (pos (W w))
  change ‖∫ v in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h v (C X) (C Y) (.inr (.inl k))‖ *
      (∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (pos (B (bi i))).2 (pos (W (wi i))).2)) ≤ _
  refine (packet9_centeredLineBirth_weightedParent_le j (κ := κ + τ) hΓ hg a h (owner 0)
    (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) (pos ∘ B) (pos ∘ W) haxes (C Y) k).trans ?_
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost (ax : Option (Fin 2)) (leg : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s ax leg := by
    cases ax <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  dsimp only
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod₀
    · exact fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    · intro v _
      let Δ := x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
      let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
      have htrans Z z a b : field Z v (a.1, a.2 + z) (b.1, b.2 + z) = field Z v a b :=
        sineWickCovariance_translate (Z.paired j).value (Z.paired j).translate _ _ z a b
      have htranslate z a b : line v (a.1, a.2 + z) (b.1, b.2 + z) = line v a b := by
        unfold line
        split
        · rw [htrans, htrans]
        · split <;> exact htrans _ _ _ _
      have he := jetKernelOneStepParentRow_eq a (line v) htranslate rate s
        (owner 0) pivot h (fun i => (z i).1) x v
      have hr : row v Δ = ‖line v (pos (B (bi (key v)))) (pos (W (wi (key v))))‖ *
          jetKernelOneStepLineWeight rate s ((pos (B (bi (key v)))).2 - (pos (W (wi (key v)))).2) :=
        mul_left_cancel₀ (pow_ne_zero 2 hs.ne') he
      change ‖line v (pos (B (bi (key v)))) (pos (W (wi (key v))))‖ *
        Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s (pos (B (bi (key v)))).2
          (pos (W (wi (key v)))).2) ≤ row v Δ
      rw [hr]
      exact mul_le_mul_of_nonneg_left (sourceWickEdgeWeight_le_lineWeight
        (κ + τ) s hκ hs.le _ _) (norm_nonneg _)
  · exact mul_nonneg (pow_nonneg (mul_nonneg hΓ hs.le) _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => hcost _ _) (Finset.prod_nonneg fun _ _ => hcost _ _))

end TiltedIsing.Impl.RG.Weak51
end
