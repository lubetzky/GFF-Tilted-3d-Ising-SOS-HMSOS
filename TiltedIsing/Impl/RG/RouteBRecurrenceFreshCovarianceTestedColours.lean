-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceCountedMarkSum
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceRestoredProducts

import TiltedIsing.Impl.RG.RouteBFieldEngineering
import Mathlib.Tactic

/-! # Test the original covariance columns before summing their colours -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- At fixed arity, allocation and input components, sum the line and
residual-entry marks and all of their original Wick colours. -/
theorem packet9_groupedFreshCovariance_testedColours_le_of_coverMass :
    ∃ K : ℝ, 0 < K ∧
    ∀ {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ δ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1)) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j + 1) (Q.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hU : max ‖1 + (P.history (j + 1)).2‖ ‖1 + (Q.history (j + 1)).2‖ ≤ 17 / 16)
    (B : Fin (r + 2) → ENNReal) (hB : ∀ i, B i < ⊤),

    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let keep : Fin (r + 2) → List (Option ℕ) → Prop := fun _ _ => True
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i) (Y.addressRemainder J)
    let ordinary i := emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (sibling i) i (c i)
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let pin := (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
      (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))
    let activity := ‖1 + (Q.history J).2‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    let W := X.sourceWickAddresses Y J false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y J false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let E := covarianceGroupedEquiv X Y J m pivot
    let L := Item5RootedCutoffColumn.placedEquiv X Y J m pivot
    let I d i := Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i
    let rows (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
        (h : ChannelIx d.family) :=
      ∑' (v : Σ z : (∀ i, I d i), CovariancePlacementColumn X Y J d (pivot r d) π owner h c z) (u : Pt),
        let a := (L (E ⟨r, d, π, owner, h, c, v⟩).val).original
        R u a * packet9RelativeSourceTest A u a.1
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    ζ ≠ 0 →
    (17 / 16 : ℝ) ^ 2 * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    (∀ d (z : ∀ i, I d i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (sibling i) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (∑' d, ∑ π, ∑ h, O * rows d π h) ≤
      ENNReal.ofReal (activity * pin) * (ENNReal.ofReal K *
        (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
          (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
            ∏ i, B i))) := by
  obtain ⟨K, hK, hcount⟩ := packet9_fieldCovarianceColor_count_of_coverMass
  refine ⟨K, hK, ?_⟩
  intro D r m P Q j pivot owner c sibling hsibling first rest hw F A κ τ b κWide c₁ cΓ M θ δ
    hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ hU B hB
    J X Y H s t ζ keep U ordinary word alloc p pin activity W R E L I rows O
    hζ hReserve hc hreg hTaylor hOrd hTest
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := half_pos hs
  have hact : 0 ≤ activity := by unfold activity; positivity
  have hpin : 0 ≤ pin := by unfold pin; positivity
  let cap := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
  let labels (d : JetKernelOneStepColorDatum (r + 2)) i :=
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then cap i (d.degree i) l else 0
  let f (d : JetKernelOneStepColorDatum (r + 2)) :=
    item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ
  let markCount (d : JetKernelOneStepColorDatum (r + 2)) :=
    ENNReal.ofReal (((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
      (17 / 16 : ℝ) ^ (∑ i, (d.degree i + 2)))
  let price := ENNReal.ofReal (activity * pin)
  have hlabel (d : JetKernelOneStepColorDatum (r + 2)) i :
      labels d i = if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then ordinary i (d.degree i) l else 0 := by
    by_cases hi : i ∈ Set.range owner
    · have heven : Even (d.degree i) := by
        obtain ⟨a, ha⟩ := d.even i
        exact ⟨a - 1, by omega⟩
      simp only [labels, cap, packet9AllocatedCoverLabelMass, hi, if_true, heven]
      exact (packet9_fieldTestedCoverMask_sum_eq d i (U i)
        (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s).symm
    · simp only [labels, cap, packet9AllocatedCoverLabelMass, hi, if_false]
  have htree (d : JetKernelOneStepColorDatum (r + 2)) (h : ChannelIx d.family) :
      h.1.val.toList.length = r + 1 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hrow (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
      (h : ChannelIx d.family) : O * rows d π h ≤ price * (ENNReal.ofReal (f d) * (markCount d * ∏ i, labels d i)) := by
    have hp := packet9_covariancePlacement_testedMass_le_restoredProducts X Y J A pivot d π owner h c F hκ hb.le ht τ
    have hm := packet9_fieldCovariance_testedMarkSum_le_colorFactor P Q j d (pivot r d) π owner h c sibling hsibling
      first rest hw F keep A hb (add_nonneg hκ hτ) hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ
      hPQ hζP hζQ hU hζ (hc d) hreg hTaylor
    have hf : 0 ≤ f d := by unfold f item5InheritedColorFactor; positivity
    refine (mul_le_mul_right hp O).trans (hm.trans_eq ?_)
    dsimp only
    rw [htree d h]
    let count : ℝ := ((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ)
    let allowance := (17 / 16 : ℝ) ^ (∑ i, (d.degree i + 2))
    let L' i := if i ∈ Set.range owner then
      ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
        (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then ordinary i (d.degree i) l else 0
    change ENNReal.ofReal (activity * count * allowance) *
        (ENNReal.ofReal (f d * pin) * ∏ i, L' i) =
      price * (ENNReal.ofReal (f d) * (markCount d * ∏ i, labels d i))
    have hprod : (∏ i, L' i) = ∏ i, labels d i :=
      Finset.prod_congr rfl fun i _ => (hlabel d i).symm
    rw [hprod, mul_assoc activity, ENNReal.ofReal_mul hact, ENNReal.ofReal_mul hf]
    unfold price markCount count allowance
    rw [ENNReal.ofReal_mul hact]
    ac_rfl
  have hs' := hcount (r := r + 1) (by omega) word (congrArg (· + 1) hw) owner U A ordinary ζ
    hb hs h₁.le hΓ hζ hReserve B hB hOrd hTest
  refine le_trans ?_ ((mul_le_mul_right hs' price).trans_eq ?_)
  swap
  · rw [show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; rfl]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  by_cases hd : r + 1 ≤ d.pairs
  · refine (Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun h _ => hrow d π h).trans_eq ?_
    rw [ite_eq_left hd]
    change (∑ π : Equiv.Perm (Fin d.external), ∑ h : ChannelIx d.family,
      price * (ENNReal.ofReal (f d) * (markCount d * ∏ i, labels d i))) =
      price * ((∑ π : Equiv.Perm (Fin d.external), ∑ h : ChannelIx d.family, ENNReal.ofReal (f d)) *
        markCount d * ∏ i, labels d i)
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun h _ => by ac_rfl
  · letI : IsEmpty (ChannelIx d.family) :=
      ⟨fun h => hd (renormalizedVertexBBF_residual_degree h.1.property h.2.val).2.1⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51
end
