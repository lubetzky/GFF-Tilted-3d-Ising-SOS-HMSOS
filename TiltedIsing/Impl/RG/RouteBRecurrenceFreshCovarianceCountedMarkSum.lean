-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceMarkSum
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceColorCount

import Mathlib.Tactic

/-! # Engineering factor for the combined covariance marks -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Convert the complete tested covariance mark sum to the normalisation
used by the colour count, retaining both its pin reserve and label masses. -/
theorem packet9_fieldCovariance_testedMarkSum_le_colorFactor
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ δ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1)) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j + 1) (Q.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hU : max ‖1 + (P.history (j + 1)).2‖ ‖1 + (Q.history (j + 1)).2‖ ≤ 17 / 16) :
    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let t := s / 2
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let Space := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i)
      (Y.addressRemainder J)
    let labels i := if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        Item5BranchPlacementLabel.emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (sibling i) i (c i)
          (d.degree i) l else 0
    let ζ := 1 + KernelChart.z H
    let cap i := ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹ * labels i
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let ℓ := h.1.val.toList.length
    let res := d.pairs - ℓ
    let pin := ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
          (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
      ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)
    let base := (E * ENNReal.ofReal ((cΓ * s) ^ res)) * ((∏ i, cap i) * pin)
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let degree := ∑ i, (d.degree i + 2)
    let allowance := (17 / 16 : ℝ) ^ degree
    let activity := ‖1 + (Q.history J).2‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    ζ ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (sibling i) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    let row (z : ∀ i, I i) (x : Space) (mark : Fin ℓ ⊕ (Fin res × Fin res)) (u : Pt) :=
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
      rootedBranchFactor X Y J d pivot v κ b t τ 0 *
        (∏ i, ∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a) *
        ∏ a, ‖A a (p.2.val a)‖ₑ
    O * (∑' z, ∑' x, ∑' mark, ∑' u, row z x mark u) ≤
      ENNReal.ofReal (activity * ((ℓ + res ^ 2 : ℕ) : ℝ) * allowance) *
      (ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
          (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
        ∏ i, labels i) := by
  intro J X Y H s t I Space g U labels ζ cap N E ℓ res pin base word alloc p O degree allowance
    activity hζ hc hreg hTaylor row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 ≤ t := (half_pos hs).le
  have hts : t ≤ s := half_le_self hs.le
  have hmass := packet9_fieldCovariance_testedMarkSum_le_of_labelSlices P Q j d pivot π owner h c
    sibling hsibling F keep A hb hκ ht hts hRate hWide hθ hθ' h₁.le hΓ.le hM hδ hP hQ hScaledP
    hScaledQ hPQ hζP hζQ hU hζ hc hreg hTaylor
  have hnorm :
      O * base =
        ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
          ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
            (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
          ∏ i, labels i :=
    packet9_fieldCovariance_colorFactor d first rest hw owner h labels (θ := θ) ζ hb hs h₁ hΓ hζ
  refine (mul_le_mul_right hmass O).trans_eq ?_
  change O * (ENNReal.ofReal (activity * ((ℓ + res ^ 2 : ℕ) : ℝ) * allowance) * base) = _
  rw [mul_left_comm, hnorm]

end TiltedIsing.Impl.RG.Weak51
end
