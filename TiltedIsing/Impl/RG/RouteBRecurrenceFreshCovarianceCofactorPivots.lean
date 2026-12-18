-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceCofactorParent
public import TiltedIsing.Impl.RG.RouteBFieldPins

import all TiltedIsing.Impl.RG.RouteBFieldPins
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import Mathlib.Tactic

/-! # Parent prices for a fresh residual-entry mark -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The cofactor carries the full covariance activity. Every parent line
uses the new pairing, and the child jet prices include the outgoing jet cost. -/
theorem packet9_fieldCofactorBirth_parent_le_testedPivotRows
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (k : ℕ) (hr : k + 1 = d.pairs - h.1.val.toList.length)
    {κ b t τ κWide c₁ cΓ M θ δ : ℝ}
    (hκ : 0 ≤ κ + τ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell j)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hP : D.item5ShellControl j (P.oldPair j) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl j (Q.toPrimitive.paired j) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let H : Hist j := fun i => X.history i.val
    let L := packet9FieldOrientations X j d pivot owner c z
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
      (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
    let cost i := item5CenteredLegCost (M * s) s (wickSineAxis L i) (α i)
    let eK := finCongr hr
    let raw (v : {v : Fin (r + 2) // v ≠ owner 0}) u :=
      let E := jetKernelOneStepParentEndpoints a h (owner 0) pivot (fun i => (z i).1) v u
      let B := jetKernelOneStepParentBlackSlot a h (owner 0) v
      let W := jetKernelOneStepParentWhiteSlot a h (owner 0) v
      let g := sineWickCovariance (Q.toPrimitive.paired j).value (wickSineAxis L B) (wickSineAxis L W) E.1 E.2
      ‖g‖ *
        jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let price v := cost (jetKernelOneStepParentBlackSlot a h (owner 0) v) *
      cost (jetKernelOneStepParentWhiteSlot a h (owner 0) v)
    let row := packet9FieldNormalizedLine Q.toPrimitive j a pivot (owner 0) h (fun i => (z i).1) L
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) M
    let ζ := max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖
    let rel := (‖1 + (Q.history j).2‖ * δ + ‖(Q.history j).2 - (P.history j).2‖) * (cΓ * s)
    let gram := ((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k)
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))
    (∀ v, (∀ u, 0 ≤ row v u) ∧ (Summable (row v) ∧ (∑' u, row v u) ≤ c₁ / s) ∧
      ∀ u, row v u ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) ∧
    ∀ x : {x : Fin (r + 2) → Pt // x (owner 0) = 0},
      (∑ i : Fin (k + 1), ∑ l : Fin (k + 1),
        rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inr (.inr (eK i, eK l))⟩, z, x⟩ κ b t τ 0) ≤
        ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal E * ‖A‖ₑ) *
          ENNReal.ofReal (gram *
            (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
              (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro X Y s a α H L G cost eK raw price row ζ rel gram A E
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hrow (v : {v : Fin (r + 2) // v ≠ owner 0}) :
      (∀ u, 0 ≤ row v u ∧ raw v u = price v * row v u) ∧
      (Summable (row v) ∧ (∑' u, row v u) ≤ c₁ / s) ∧
      ∀ u, row v u ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ := by
    have haxes := inheritedComponent_axes_of_selected d pivot owner c z H (X.source j) α hc
    exact fieldParentLine_read Q.toPrimitive j a pivot (owner 0) h (fun i => (z i).1) L
      hRate hWide hθ hθ' h₁ hΓ hM hScaledQ haxes v
  refine ⟨fun v => ⟨fun u => ((hrow v).1 u).1, (hrow v).2⟩, ?_⟩
  intro x
  let Δ (v : {v : Fin (r + 2) // v ≠ owner 0}) :=
    x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
  let B (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
  let W (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
  let R := (∏ i, cost (B (contractionResidualBlack h.2.val i))) *
    ∏ i, cost (W (contractionResidualWhite h.2.val i))
  have hgram : 0 ≤ gram := by
    unfold gram rel ζ
    positivity
  let e := t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs))
  have he : 0 ≤ E := by dsimp only [E]; positivity
  have hj := packet9_field_parentLegCosts_mul_outgoingJet_le d h pivot owner z L
    (mul_nonneg hM hs.le) hs.le ht hts
  change e * ((∏ v, price v) * R) ≤ _ at hj
  have hrows : (∏ v, raw v (Δ v)) = (∏ v, price v) * ∏ v, row v (Δ v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((hrow v).1 (Δ v)).2
  have hp := packet9_rootedFieldCofactorBirth_sum_le_relativeRows P Q j d pivot π owner h c z x
    (κ := κ) (b := b) (t := t) (τ := τ) hκ hΓ hM hP hQ hPQ hζP hζQ hδ hc k hr
  dsimp only at hp
  let w := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
    (fun i => (z i).1, x)).val
  have hw (i) : (w i).1 = α i := by
    have hi := jetKernelOneStepSpatialEquiv_symm_occurrence a (owner 0) pivot (fun i => (z i).1) x i
    have hp := congrArg (fun v : JetLeg × Pt => v.1) hi
    exact hp
  let cost' i := item5CenteredLegCost (M * s) s (wickSineAxis L i) (w i).1
  have hcost : cost' = cost := by
    funext i
    exact congrArg (item5CenteredLegCost (M * s) s (wickSineAxis L i)) (hw i)
  change _ ≤ ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (((((k + 1 : ℕ) : ℝ) ^ 2) * (rel * (ζ * cΓ * s) ^ k *
      ((∏ i, cost' (B (contractionResidualBlack h.2.val (eK i)))) *
        ∏ i, cost' (W (contractionResidualWhite h.2.val (eK i)))))) *
      ∏ v, raw v (Δ v)) at hp
  rw [hcost, eK.prod_comp (fun i => cost (B (contractionResidualBlack h.2.val i))),
    eK.prod_comp (fun i => cost (W (contractionResidualWhite h.2.val i)))] at hp
  have hraw : ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (((((k + 1 : ℕ) : ℝ) ^ 2) * (rel * (ζ * cΓ * s) ^ k * R)) *
      ∏ v, raw v (Δ v)) =
    ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (gram * R * ∏ v, raw v (Δ v)) := by
    unfold gram
    ac_rfl
  refine hp.trans (hraw.le.trans ?_)
  rw [hrows, ENNReal.ofReal_mul he]
  have hcombine : ENNReal.ofReal e * ENNReal.ofReal (gram * R * ((∏ v, price v) * ∏ v, row v (Δ v))) =
      ENNReal.ofReal (gram * (e * ((∏ v, price v) * R)) * ∏ v, row v (Δ v)) := by
    have he₀ : 0 ≤ e := pow_nonneg ht _
    rw [← ENNReal.ofReal_mul he₀]
    congr 1
    ac_rfl
  rw [show ((d.external.factorial : ENNReal)⁻¹ * (ENNReal.ofReal E * ENNReal.ofReal e) * ‖A‖ₑ) *
      ENNReal.ofReal (gram * R * ((∏ v, price v) * ∏ v, row v (Δ v))) =
      ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal E * ‖A‖ₑ) *
        (ENNReal.ofReal e * ENNReal.ofReal (gram * R * ((∏ v, price v) * ∏ v, row v (Δ v)))) by ac_rfl,
    hcombine]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj hgram)
    (Finset.prod_nonneg fun v _ => ((hrow v).1 (Δ v)).1)

end TiltedIsing.Impl.RG.Weak51
end
