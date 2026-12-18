-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSelectedCover
public import TiltedIsing.Impl.RG.RouteBInheritedColumnReindex

import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildNormalized
import TiltedIsing.Impl.RG.RouteBRecurrenceFreshColorCount

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.RouteBFieldCountedColumns
import Mathlib.Tactic

/-! # Count the original fresh child columns at a fixed allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

section

variable {D : KernelChart} {r m : ℕ} (P₀ Q₀ : Item5PrimitivePrefix D) (j : ℕ)
    (pivots : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) ((P₀.replaceBefore Q₀ (j + 1)).paired (j + 1)) κWide c₁ cΓ M)
    (B : Fin (r + 2) → ENNReal) (hB : ∀ i, B i < ⊤)

include hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg hB

/-- Sum the tested fresh child over all colours, channels and exterior
permutations at its original ordered allocation and cutoff. -/
theorem packet9_freshChild_testedColumns_le_of_coverBounds :
    let J := j + 1
    let X := P₀.replaceBefore Q₀ J
    let Y := P₀.replaceBefore Q₀ (J + 1)
    let Z i := if i < k then Y else X
    let K (V : Item5PrimitivePrefix D) : Hist J := fun a => V.history a.val
    let H : Hist J := K X
    let s := infraredScale D.shell J
    let pivot := pivots r
    let I d i := Item5ChildAllocation (L := JetLeg) d.family (pivot d) owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z (K Y)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let U i := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) (K (Z i)) ((Z i).source J) F τ (fun _ => True)
        ((Z i).addressRemainder J)
    let ordinary i := if i = k then emptyBirthSelectedLabelMass X H (K Y) F κ τ b (M * s)
      (fun _ => True) (c i) else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M * s)
        (fun _ => True) k i (c i)
    let R := item5RelativeOccurrenceRow (X.sourceWickAddresses Y J false)
      (D.item5PositiveAddressTransport.wick X Y J false m) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let pin := ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
      (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))
    let rows (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
        (h : ChannelIx d.family) :=
      ∑' (u : Pt) (z : ∀ i, I d i) (x : P), ∑' w,
        packet9InheritedCountedColumnMass X Y J pivots owner c k A R d π h u z x w
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    (∀ d (z : ∀ i, I d i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (k ∉ Set.range owner → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∑' d, ∑ π, ∑ h, O * rows d π h) ≤
      pin * (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
        (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) *
          (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, B i)) := by
  intro J X Y Z K H s pivot I P t ζ ξ p word alloc U ordinary R O pin rows
    hlo hmax hξlo hξmax hreserve hc hOrd hTest hsel hreg
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo)
  let cap := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let f (d : JetKernelOneStepColorDatum (r + 2)) :=
    ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)
  let fee (d : JetKernelOneStepColorDatum (r + 2)) := ∏ i,
    ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then cap i (d.degree i) l else 0
  have hrow d π h : O * rows d π h ≤ pin * (f d * fee d) := by
    have hf := packet9_fieldBirth_testedColumns_le_colorFactor P₀ Q₀ j d (pivot d) π owner h c k
      first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg hlo hmax hξlo hξmax (hc d) hsel hreg
    dsimp only at hf
    let Uraw i := if i = k then packet9SourcedBirthCutoffInput X Y J F τ (fun _ => True)
      else packet9SourcedCutoffInput (D := D) (K (Z i)) ((Z i).source J) F τ (fun _ => True)
        ((Z i).addressRemainder J)
    let labels i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then cap i (d.degree i) l else 0
    have hlabels (i : Fin (r + 2)) :
        labels i =
          if i ∈ Set.range owner then ∑ l, if d.mask i l then
            if i = k then
              packet9TestedCoverLabelMass ((Item5CenteredState.localState D).prepared H
                (fun e v w => Y.source J e v w - X.source J e v w))
                (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l +
              ENNReal.ofReal (18 * ‖ξ - ζ‖) *
                packet9TestedCoverLabelMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
                  (X.addressRemainder J)) (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l
            else packet9TestedCoverLabelMass (Uraw i)
              (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l
            else 0
          else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then ordinary i (d.degree i) l else 0 := by
      by_cases hi : i ∈ Set.range owner
      · have heven : Even (d.degree i) := by
          obtain ⟨a, ha⟩ := d.even i
          exact ⟨a - 1, by omega⟩
        simp only [labels, hi, ite_true, cap, packet9AllocatedCoverLabelMass, heven]
        rw [← packet9_fieldTestedCoverMask_sum_eq d i (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hm : d.mask i l
        · simp only [hm, ite_true]
          by_cases hik : i = k
          · simpa only [U, ite_eq_left hik] using
              packet9_freshSelectedCover_testedLabelMass X Y J _ _ F τ
                (fun a => A (item5AllocationSlotsEquiv owner i a).val) l hb.le hs.le
          · simp only [U, Uraw, ite_eq_right hik]
        · simp only [hm, ite_false]
      · simp only [labels, hi, ite_false, cap, packet9AllocatedCoverLabelMass]
    let rows₀ := O * rows d π h
    have hpos : 0 ≤ item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ := by
      unfold item5InheritedColorFactor
      positivity
    have hs₀ : rows₀ ≤ (f d * pin) * fee d := by
      have hf' : rows₀ ≤ ENNReal.ofReal (item5InheritedColorFactor d word alloc b s
          (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
          ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
            (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
          ∏ i, ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * labels i := by
        simp only [hlabels, ordinary, ite_apply]
        unfold rows₀ rows packet9InheritedCountedColumnMass
        exact hf
      rw [ENNReal.ofReal_mul hpos] at hf'
      exact hf'
    exact hs₀.trans_eq (by ac_rfl)
  have hsum := packet9_fieldBirthColor_count_of_coverMass (r := r + 1) (by omega)
    word (congrArg (· + 1) hw) owner U A ordinary ζ hb hs h₁.le hΓ hζ (by norm_num) hreserve B hB hOrd hTest
  refine (ENNReal.tsum_le_tsum fun d => Finset.sum_le_sum fun π _ =>
    Finset.sum_le_sum fun h _ => hrow d π h).trans ?_
  have hsplit (d : JetKernelOneStepColorDatum (r + 2)) :
      (∑ _π : Equiv.Perm (Fin d.external), ∑ _h : ChannelIx d.family, pin * (f d * fee d)) =
        pin * ((∑ _π : Equiv.Perm (Fin d.external), ∑ _h : ChannelIx d.family, f d) * fee d) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hsplit, ENNReal.tsum_mul_left]
  have hr : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_add_one _
  rw [hr] at hsum
  exact mul_le_mul_right hsum pin

end

end TiltedIsing.Impl.RG.Weak51
end
