-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildGrouped

import all TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import Mathlib.Tactic

/-! # Sum the child-marked branch over ordered allocations -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum all child-marked columns at the current switch. Each sourced
child contributes its ordered tested cap and each empty child contributes
its component cap. The remaining pin price is attached to the allocation. -/
theorem packet9_testedFreshChildBranch_le_of_coverBounds
    {D : KernelChart} {m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) ((P.replaceBefore Q (j + 1)).paired (j + 1)) κWide c₁ cΓ M)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Fin (r + 2) →
      Item5InputComponent → ENNReal)
    (hB : ∀ r owner k i c, B r owner k i c < ⊤) :
    let J := j + 1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J + 1)
    let H (V : Item5PrimitivePrefix D) : Hist J := fun a => V.history a.val
    let Z r (k i : Fin (r + 2)) := if i < k then Y else X
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let s := infraredScale D.shell J
    let t := s / 2
    let U r k i := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) (H (Z r k i)) ((Z r k i).source J) F τ (fun _ => True)
        ((Z r k i).addressRemainder J)
    let ordinary r (k i : Fin (r + 2)) c := if i = k then
      emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M * s) (fun _ => True) c
      else emptyChildLabelMass (Z r k i) (Z r k i) j F κ τ b (M * s) (fun _ => True) k i c
    let W := X.sourceWickAddresses Y J false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y J false m) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let C r (owner : Fin (m + 1) → Fin (r + 2)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))) *
      (ENNReal.ofReal (item5InheritedAllocationFactor (first :: rest)
        (owner ∘ Fin.cast (congrArg (· + 1) hw))) *
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)))
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    (∀ r owner k i c, i ∉ Set.range owner → c ∈ Item5CenteredState.selection D J [] →
      (∑' n, ∑ l, ordinary r k i c n l) ≤ B r owner k i c) →
    (∀ r owner k i, i ∈ Set.range owner → packet9TestedPositiveCoverMass (U r k i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B r owner k i .regular) →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤ →
    (∀ r (k i : Fin (r + 2)), i ≠ k → Item5OrdinaryRow.mass
      ((Z r k i).inheritedOrdinaryRegularRows (Z r k i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    O * (∑' (v : InheritedGroupedColumn X Y J m pivot) (u : Pt),
      packet9InheritedColumnMassAt X Y J pivot A R v u) ≤
      ∑' r, ∑ owner : Fin (m + 1) → Fin (r + 2), ∑ k : Fin (r + 2),
        C r owner * ∏ i, ∑ c ∈ Item5InputComponent.all, B r owner k i c := by
  intro J X Y H Z ζ ξ s t U ordinary W R O C hlo hmax hξlo hξmax hr hOrd hSource hsel hreg
  let I r owner c k := InheritedFixedAllocationColumn (m := m) X Y J (pivot r) owner c k
  let row r owner c k (v : I r owner c k) (u : Pt) :=
    packet9InheritedGroupedColumnMass X Y J pivot owner c k A R v u
  have hsum := inheritedColumnSeries_le I row O (fun r owner _ => C r owner) B
  refine (le_of_eq ?_).trans (hsum ?_)
  · apply congrArg (O * ·)
    change (∑' (v : Σ r, Σ owner, Σ c, Σ k, I r owner c k) (u : Pt),
      packet9InheritedColumnMassAt X Y J pivot A R v u) = _
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun r => ?_
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun owner => ?_
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun c => ?_
    rw [ENNReal.tsum_sigma']
  · intro r owner c k
    have hh := packet9_groupedFreshChild_testedColumns_le_of_coverBounds P Q j pivot owner c k
      first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg
      (fun i => B r owner k i (c i)) (fun i => hB r owner k i (c i))
      hlo hmax hξlo hξmax hr
      (fun i hi hc => hOrd r owner k i (c i) hi hc)
      (fun i hi hc => by simpa only [hc] using hSource r owner k i hi)
      (fun _ => hsel) (fun i _ hi => hreg r k i hi)
    simpa only [C, mul_assoc, row] using hh

end TiltedIsing.Impl.RG.Weak51
end
