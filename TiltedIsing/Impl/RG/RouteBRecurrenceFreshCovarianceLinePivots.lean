-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceLineRows
public import TiltedIsing.Impl.RG.RouteBFieldPins

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import Mathlib.Tactic

/-! # Normalize the fresh line parent before the tested pivot sum -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The actual parent product absorbs its centered leg and outgoing
jet costs into the child weights. The selected line keeps its
chronological activity after that division. -/
theorem packet9_fieldLineBirth_parent_le_testedPivotRows
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin h.1.val.toList.length)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    {κ b t τ κWide c₁ cΓ M θ δ : ℝ}
    (hκ : 0 ≤ κ + τ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell j)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hP : D.item5ShellControl j (P.oldPair j) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl j (P.toPrimitive.paired j) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl j (Q.toPrimitive.paired j) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κWide c₁ cΓ M δ)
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
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let raw (v : {v : Fin (r + 2) // v ≠ owner 0}) u :=
      let E := jetKernelOneStepParentEndpoints a h (owner 0) pivot (fun i => (z i).1) v u
      let B := jetKernelOneStepParentBlackSlot a h (owner 0) v
      let W := jetKernelOneStepParentWhiteSlot a h (owner 0) v
      let f := sineWickCovariance (P.toPrimitive.paired j).value (wickSineAxis L B) (wickSineAxis L W) E.1 E.2
      let g := sineWickCovariance (Q.toPrimitive.paired j).value (wickSineAxis L B) (wickSineAxis L W) E.1 E.2
      ‖(if key v = k then g - f else if key v < k then g else f)‖ *
        jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let price v := cost (jetKernelOneStepParentBlackSlot a h (owner 0) v) *
      cost (jetKernelOneStepParentWhiteSlot a h (owner 0) v)
    let row v u := raw v u / price v
    let activity v := if key v = k then
      ‖1 + (Q.history j).2‖ * δ + ‖(Q.history j).2 - (P.history j).2‖ else 1
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))
    (∀ v, (∀ u, 0 ≤ row v u) ∧ (Summable (row v) ∧ (∑' u, row v u) ≤ activity v * (c₁ / s)) ∧
      ∀ u, row v u ≤ activity v * ((cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ)) ∧
    ∀ x : {x : Fin (r + 2) → Pt // x (owner 0) = 0},
      rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inr (.inl k)⟩, z, x⟩ κ b t τ 0 ≤
        ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal E * ‖A‖ₑ) *
          ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length) *
            (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
              (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro X Y s a α H L G cost key raw price row activity A E
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hrow (v : {v : Fin (r + 2) // v ≠ owner 0}) :
      (∀ u, 0 ≤ row v u ∧ raw v u = price v * row v u) ∧
      (Summable (row v) ∧ (∑' u, row v u) ≤ activity v * (c₁ / s)) ∧
      ∀ u, row v u ≤ activity v * ((cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) := by
    let B := jetKernelOneStepParentBlackSlot a h (owner 0) v
    let W := jetKernelOneStepParentWhiteSlot a h (owner 0) v
    have haxes : D.loc = .sine ∧ 0 < j ∨ wickSineAxis L B = none ∧ wickSineAxis L W = none :=
      (inheritedComponent_axes_of_selected d pivot owner c z H (X.source j) α hc).imp_right
        fun hn => by
          have hL (i) : L i = none := hn i
          simp only [wickSineAxis, hL, Option.bind_none, and_self]
    exact packet9_relativeLineBirth_removeLegCosts P Q j
      hRate hWide hθ hθ' h₁ hΓ hM hδ hP hScaledP hScaledQ hPQ a (owner 0) h pivot
        (fun i => (z i).1) k v (wickSineAxis L B) (wickSineAxis L W) haxes
  refine ⟨fun v => ⟨fun u => ((hrow v).1 u).1, (hrow v).2⟩, ?_⟩
  intro x
  let Δ (v : {v : Fin (r + 2) // v ≠ owner 0}) :=
    x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
  let B (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
  let W (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
  let R := (∏ i, cost (B (contractionResidualBlack h.2.val i))) *
    ∏ i, cost (W (contractionResidualWhite h.2.val i))
  let gram := (cΓ * s) ^ (d.pairs - h.1.val.toList.length)
  let e := t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs))
  have he : 0 ≤ E := by dsimp only [E]; positivity
  have hj := packet9_field_parentLegCosts_mul_outgoingJet_le d h pivot owner z L
    (mul_nonneg hM hs.le) hs.le ht hts
  change e * ((∏ v, price v) * R) ≤ _ at hj
  have hrows : (∏ v, raw v (Δ v)) = (∏ v, price v) * ∏ v, row v (Δ v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((hrow v).1 (Δ v)).2
  have hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M := by
    change D.item5ShellControl j (if j < j then Q.toPrimitive.paired j else P.toPrimitive.paired j)
      κWide c₁ cΓ M
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact hScaledP
  have hp := packet9_rootedFieldLineBirth_le_relativeRows X Y j d pivot π owner h c k z x
    (κ := κ) (b := b) (t := t) (τ := τ) hκ hΓ hM hg hc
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
  have hPX : (X.paired j).value = (P.toPrimitive.paired j).value := by
    change (if j < j then Q.toPrimitive.paired j else P.toPrimitive.paired j).value = _
    rw [ite_eq_right (Nat.lt_irrefl _)]
  have hQY : (Y.paired j).value = (Q.toPrimitive.paired j).value := by
    change (if j < j + 1 then Q.toPrimitive.paired j else P.toPrimitive.paired j).value = _
    rw [ite_eq_left (Nat.lt_succ_self _)]
  rw [hPX, hQY] at hp
  change _ ≤ ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (gram * ((∏ i, cost' (B (contractionResidualBlack h.2.val i))) *
      ∏ i, cost' (W (contractionResidualWhite h.2.val i))) * ∏ v, raw v (Δ v)) at hp
  rw [hcost] at hp
  change _ ≤ ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (gram * R * ∏ v, raw v (Δ v)) at hp
  refine hp.trans ?_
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
    (mul_le_mul_of_nonneg_left hj (pow_nonneg (mul_nonneg hΓ hs.le) _))
    (Finset.prod_nonneg fun v _ => ((hrow v).1 (Δ v)).1)

end TiltedIsing.Impl.RG.Weak51
end
