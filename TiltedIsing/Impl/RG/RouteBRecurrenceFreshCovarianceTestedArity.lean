-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceTestedColours
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceColourFibres

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget
import Mathlib.Tactic

/-! # Sum the input components of the tested covariance branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- At fixed arity and ordered allocation, sum all input-component,
colour, and covariance-mark choices of the original cutoff branch. -/
theorem packet9_groupedFreshCovariance_testedArity_le_of_coverMass :
    ∃ K : ℝ, 0 < K ∧
    ∀ {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2))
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
    ,

    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (fun _ => True) (Y.addressRemainder J)
    let ordinary i c := emptyChildLabelMass Y Y j F κ τ b (M * s) (fun _ => True) (sibling i) i c
    let S i := packet9TestedPositiveCoverMass (U i) (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
    let E i := ∑ c ∈ Item5CenteredState.selection D J [], ∑' n, ∑ l, ordinary i c n l
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let pin := (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
      (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))
    let activity := ‖1 + (Q.history J).2‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    let row := packet9CovarianceColourFibreMass X Y J A pivot F κ b τ s t
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    ζ ≠ 0 →
    (17 / 16 : ℝ) ^ 2 * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (fun _ => True) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => Y.inheritedTaylorChild Y J F τ (fun _ => True) (sibling i) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ i ∈ Set.range owner, S i < ⊤) → (∀ i ∉ Set.range owner, E i < ⊤) →
    (∑' (c : Fin (r + 2) → Item5InputComponent) (d : JetKernelOneStepColorDatum (r + 2))
      (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family), O * row ⟨r, owner, c, d, π, h⟩) ≤
      ENNReal.ofReal (activity * pin) * (ENNReal.ofReal K *
        (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
          (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
            ∏ i, if i ∈ Set.range owner then S i else E i))) := by
  obtain ⟨K, hK, hcol⟩ := packet9_groupedFreshCovariance_testedColours_le_of_coverMass
  refine ⟨K, hK, ?_⟩
  intro D r m P Q j pivot owner sibling hsibling first rest hw F A κ τ b κWide c₁ cΓ M θ δ
    hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ hU
    J X Y H s t ζ U ordinary S E word alloc p pin activity row O
    hζ hReserve hreg hTaylor hS hE
  let selected i := Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (fun _ => first))
  let I (d : JetKernelOneStepColorDatum (r + 2)) i :=
    Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i
  have hsel (d : JetKernelOneStepColorDatum (r + 2)) (z : ∀ i, I d i) i :
      Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2) = selected i := by
    simp only [selected, Item5CenteredState.selection, List.map_eq_nil_iff]
  let cap i c := if i ∈ Set.range owner then if c = .regular then S i else 0
    else if c ∈ Item5CenteredState.selection D J [] then ∑' n, ∑ l, ordinary i c n l else 0
  let fee := ENNReal.ofReal (activity * pin) * (ENNReal.ofReal K *
    (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := half_pos hs
  have hcap (i) :
      (∑ c ∈ Item5InputComponent.all, cap i c) = if i ∈ Set.range owner then S i else E i := by
    by_cases hi : i ∈ Set.range owner
    · simp only [cap, hi, ite_true, Finset.sum_ite_eq']
      simp [Item5InputComponent.all]
    · simp only [cap, hi, ite_false, E, ← Finset.sum_filter]
      congr 1
      ext c
      cases c <;> simp [Item5InputComponent.all]
  have hcapFin i c : cap i c < ⊤ := by
    have hm : cap i c ≤ ∑ c ∈ Item5InputComponent.all, cap i c :=
      Finset.single_le_sum (fun _ _ => zero_le) (by cases c <;> simp [Item5InputComponent.all])
    rw [hcap] at hm
    exact hm.trans_lt (by split_ifs with hi; exacts [hS i hi, hE i hi])
  have hnil i (hi : i ∉ Set.range owner) : item5AllocationSlots owner i = [] := by
    by_contra hn
    obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil _ hn
    exact hi ⟨a.val, a.property⟩
  have hcomponent (c : Fin (r + 2) → Item5InputComponent) :
      (∑' (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family),
        O * row ⟨r, owner, c, d, π, h⟩) ≤ fee * ∏ i, cap i (c i) := by
    by_cases hc : ∀ i, c i ∈ selected i
    · have ho i (hi : i ∉ Set.range owner) :
          (∑' n, ∑ l, ordinary i (c i) n l) ≤ cap i (c i) := by
        have hh : c i ∈ Item5CenteredState.selection D J [] := by
          simpa only [selected, hnil i hi, List.map_nil] using hc i
        simp only [cap, hi, ite_false, hh, ite_true, le_rfl]
      have hsrc i (hi : i ∈ Set.range owner) : S i ≤ cap i (c i) := by
        have hin := hi
        obtain ⟨a, ha⟩ := hin
        have hn : item5AllocationSlots owner i ≠ [] :=
          List.ne_nil_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)
        have hh : c i = .regular := by
          simpa [selected, Item5CenteredState.selection, hn] using hc i
        simp only [cap, hi, ite_true, hh, le_rfl]
      have h := hcol P Q j pivot owner c sibling hsibling first rest hw F A hb hκ hτ
        hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ hU
        (fun i => cap i (c i)) (fun i => hcapFin i (c i)) hζ hReserve
        (fun d z i => (hsel d z i).symm ▸ hc i) hreg hTaylor ho hsrc
      have hread (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
          (h : ChannelIx d.family) :
          row ⟨r, owner, c, d, π, h⟩ =
            ∑' (v : Σ z : (∀ i, I d i), CovariancePlacementColumn X Y J d (pivot r d) π owner h c z) (u : Pt),
              let W := X.sourceWickAddresses Y J false
              let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y J false m)
                F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
              let E := covarianceGroupedEquiv X Y J m pivot
              let L := Item5RootedCutoffColumn.placedEquiv X Y J m pivot
              let a := (L (E ⟨r, d, π, owner, h, c, v⟩).val).original
              R u a * packet9RelativeSourceTest A u a.1 := rfl
      simp only [hread]
      simp_rw [tsum_fintype]
      refine h.trans_eq ?_
      change ENNReal.ofReal (activity * pin) * (ENNReal.ofReal K *
        (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
          (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
            ∏ i, cap i (c i)))) = fee * ∏ i, cap i (c i)
      simp only [fee, mul_assoc]
    · have hz (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
          (h : ChannelIx d.family) : row ⟨r, owner, c, d, π, h⟩ = 0 :=
        packet9_covariancePlacement_testedMass_eq_zero_of_unselected X Y J A pivot d π owner h c F κ b t τ
          (fun z h' => hc fun i => hsel d z i ▸ h' i)
      simp only [hz, mul_zero, tsum_zero, zero_le]
  refine (ENNReal.tsum_le_tsum hcomponent).trans_eq ?_
  simp only [ENNReal.tsum_mul_left]
  rw [inheritedChildLabelCap_tsum_componentProduct (fun _ => cap) (fun _ => false)]
  simp only [Bool.false_eq_true, ite_false, hcap, fee, mul_assoc]

end TiltedIsing.Impl.RG.Weak51
end
