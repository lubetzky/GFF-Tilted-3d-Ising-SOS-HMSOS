-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceTestedChildren
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceLinePivots

import Mathlib.Tactic

/-! # Fresh covariance line with ordered tests -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- A tested covariance line has one smallness factor whether its child
pivot is fixed by a source or summed as an ordinary pivot. -/
theorem packet9_fieldLineBirth_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin h.1.val.toList.length)
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b t κWide c₁ cΓ M θ δ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell (j + 1))
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1)) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j + 1) (Q.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) κWide c₁ cΓ M δ) :
    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let Space := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i)
      (Y.addressRemainder J)
    let cap i := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        Item5BranchPlacementLabel.emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (sibling i) i (c i)
          (d.degree i) l else 0
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let C := ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ) *
      ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))
    let activity := ‖1 + (Q.history J).2‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    1 + KernelChart.z H ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (sibling i) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      rootedBranchFactor X Y J d pivot ⟨π, owner, h, ⟨c, .inr (.inl k)⟩, z, x⟩ κ b t τ 0 *
        (∏ i, (∑' a, rootedRequestMass X Y J d pivot ⟨π, owner, h, ⟨c, .inr (.inl k)⟩, z, x⟩
          F κ τ i (keep i) u a)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      C * ((∏ i, cap i) * (ENNReal.ofReal activity *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner},
            c₁ / s)))) := by
  intro J X Y H s I Space g U cap N C activity hζ hc hreg hTaylor
  let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let V := {v : Fin (r + 2) // v ≠ owner 0}
  let ax z := packet9FieldOrientations X J d pivot owner c z
  let act u := if u = k then activity else 1
  let unitPoint := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  let unitTotal := c₁ / s
  let point u := act u * unitPoint
  let total u := act u * unitTotal
  let row (z : ∀ i, I i) (q : Fin h.1.val.toList.length) (u : Pt) :=
    let v := K.symm q
    let y := fun i => (z i).1
    let E := jetKernelOneStepParentEndpoints d.family h (owner 0) pivot y v u
    let B := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
    let W := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
    let α := wickSineAxis (ax z) B
    let β := wickSineAxis (ax z) W
    let f := sineWickCovariance (P.toPrimitive.paired J).value α β E.1 E.2
    let g := sineWickCovariance (Q.toPrimitive.paired J).value α β E.1 E.2
    let price := item5CenteredLegCost (M * s) s α (jetKernelOneStepRelativeOccurrence d.family pivot y B).1 *
      item5CenteredLegCost (M * s) s β (jetKernelOneStepRelativeOccurrence d.family pivot y W).1
    (‖(if q = k then g - f else if q < k then g else f)‖ *
      jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)) / price
  let parent (z : ∀ i, I i) (x : Space) :=
    rootedBranchFactor X Y J d pivot ⟨π, owner, h, ⟨c, .inr (.inl k)⟩, z, x⟩ κ b t τ 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ha (u) : 0 ≤ act u := by
    unfold act activity
    split <;> positivity
  have hpoint₀ (u) : 0 ≤ point u := by
    unfold point unitPoint
    positivity [ha u]
  have hparent z := packet9_fieldLineBirth_parent_le_testedPivotRows P Q J d pivot π owner h c k z
    hκ hb.le ht hts hRate hWide hθ hθ' h₁ hΓ hM hδ hP hScaledP hScaledQ hPQ (hc z)
  have hrow z q u : 0 ≤ row z q u := by
    simpa only [row, K, Equiv.apply_symm_apply] using ((hparent z).1 (K.symm q)).1 u
  have hpoint z (v : V) (u : Pt) : row z (K v) u ≤ point (K v) := by
    simpa only [row, point, act, activity, unitPoint, Equiv.symm_apply_apply] using
      ((hparent z).1 v).2.2 u
  have htotal z (v : V) : Summable (row z (K v)) ∧ (∑' u, row z (K v) u) ≤ total (K v) := by
    simpa only [row, total, act, activity, unitTotal, Equiv.symm_apply_apply] using ((hparent z).1 v).2.1
  refine (packet9_fieldCovariance_testedSum_le_of_labelSlices X Y j d pivot π owner h c (.inl k)
    sibling hsibling F keep A hb hM C hζ hc hreg hTaylor parent row point total hrow hpoint₀
    (fun z v _ => hpoint z v) (fun z v _ => htotal z v) ?_).trans_eq ?_
  swap
  · let pin (v : V) := v.val ∈ Set.range owner
    have hAct : (∏ v : {v : V // pin v}, act (K v.val)) *
        (∏ v : {v : V // ¬pin v}, act (K v.val)) = activity := by
      rw [Fintype.prod_subtype_mul_prod_subtype pin (fun v => act (K v)), K.prod_comp act]
      simp [act]
    have hPin₀ : 0 ≤ ∏ v : {v : V // pin v}, act (K v.val) :=
      Finset.prod_nonneg fun v _ => ha (K v.val)
    have hFree₀ : 0 ≤ ∏ v : {v : V // ¬pin v}, act (K v.val) :=
      Finset.prod_nonneg fun v _ => ha (K v.val)
    apply congrArg (fun w => C * ((∏ i, cap i) * w))
    change ENNReal.ofReal (∏ v : {v : V // pin v}, point (K v.val)) *
        ENNReal.ofReal (∏ v : {v : V // ¬pin v}, total (K v.val)) = _
    simp only [point, total, Finset.prod_mul_distrib, ENNReal.ofReal_mul hPin₀, ENNReal.ofReal_mul hFree₀]
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul hPin₀, hAct]
    simp only [unitPoint, unitTotal, Finset.prod_mul_distrib, pin]
    congr!
  · intro z x
    have hjet i : 0 ≤ (ax z i).elim 1 (fun _ => M * s) *
        s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
      cases ax z i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
    have hgram : 0 ≤ (cΓ * s) ^ (d.pairs - h.1.val.toList.length) :=
      pow_nonneg (mul_nonneg hΓ hs.le) _
    have hjets := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hjet i)
    have hp := (hparent z).2 x
    dsimp only at hp
    rw [mul_assoc ((cΓ * s) ^ _), ENNReal.ofReal_mul hgram, ENNReal.ofReal_mul hjets,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hjet i), ← mul_assoc] at hp
    simpa only [parent, row, C, K, Equiv.symm_apply_apply] using hp

end TiltedIsing.Impl.RG.Weak51
end
