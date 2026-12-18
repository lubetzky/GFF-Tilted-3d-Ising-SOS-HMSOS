-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildSlices

import Mathlib.Tactic

/-! # Sum the complete Wick colours of a scalar child mark -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The child-marked part of the final scalar switch sums at the
strengthened degree price, with the selected child distinguished
throughout the colour and Wick-history count. -/
theorem packet9_vacuumChildBirth_allColors_le
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m+1) → Fin (r+1)) (c : Fin (r+1) → Item5InputComponent) (k : Fin (r+1))
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) :
    let J := j+1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J+1)
    let Z i := if i < k then Y else X
    let I (d : SourceRGVacuumColorDatum (r+1)) i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r+1) → Pt // x (owner 0) = 0}
    let V (d : SourceRGVacuumColorDatum (r+1)) (h : ChannelIx d.family)
      (z : ∀ i, I d i) (x : Space) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let s := infraredScale D.shell J
    let H (T : Item5PrimitivePrefix D) : Hist J := fun a => T.history a.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let U i := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) (H (Z i)) ((Z i).source J) F τ (fun _ => True) ((Z i).addressRemainder J)
    let ordinary i := if i = k then emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M*s) (fun _ => True) (c i)
      else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M*s) (fun _ => True) k i (c i)
    let a := (17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)
    let p := (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    D.item5ShellControl J (X.paired J) κWide c₁ cΓ M →
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 → 4 * a ≤ 1 / 2 →
    (∀ d (z : ∀ i, I d i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, i = k → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => (Z i).inheritedTaylorChild (Z i) J F τ (fun _ => True) k i (v.1+1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∀ (B : Fin (r+1) → ENNReal), (∀ i, B i < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun t => A (item5AllocationSlotsEquiv owner i t).val) κ b s ≤ B i) →
    (∑' d : SourceRGVacuumColorDatum (r+1), ∑ h : ChannelIx d.family,
        ∑' (u : Pt) (z : ∀ i, I d i) (x : Space),
      let pin := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      Item5VacuumRootedLabel.parentMass X Y J d u (V d h z x) (κ+τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y J d u (V d h z x) F κ τ i (fun _ => True)) *
        ∏ q, ‖A q (pin.2.val q)‖ₑ) ≤
      ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁)^((1-θ)*(p : ℝ)) * s ^ (-(2*θ*(p : ℝ))))) *
      (ENNReal.ofReal ((c₁ / cΓ)^r * (1/2 : ℝ)^r) * ∏ i, B i) := by
  intro J X Y Z I Space V s H ζ ξ U ordinary a p hScaled hζ hξ hmax hReserve
    hSel hMarked hReg hTaylor B hB hOrd hTest
  let lam := c₁ / cΓ
  let mass := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
  let colour (d : SourceRGVacuumColorDatum (r+1)) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  let prefactor := ((m+1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁)^((1-θ)*(p : ℝ)) * s ^ (-(2*θ*(p : ℝ))))
  let weight (d : SourceRGVacuumColorDatum (r+1)) :=
    ((r+1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, a ^ (d.degree i + 2)
  let counted (d : SourceRGVacuumColorDatum (r+1)) :=
    ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
      ((r+1).factorial : ℝ) * lam ^ r * ∏ i, a ^ (d.degree i + 2))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ha : 0 ≤ a := by unfold a; positivity
  have hPre : 0 ≤ prefactor := by unfold prefactor; positivity
  have hct (d : SourceRGVacuumColorDatum (r+1)) :
      (Fintype.card (ChannelIx d.family) : ENNReal) * ENNReal.ofReal (weight d) = counted d := by
    unfold counted weight
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.card_eq_fintype_card]
    ring
  have hSum := packet9_vacuumInheritedColor_count_of_coverMass owner U A ordinary ha
    (div_nonneg h₁.le hΓ.le) hReserve hb hs B hB hOrd hTest
  calc
    _ ≤ ∑' d, ENNReal.ofReal prefactor * (counted d * colour d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      calc
        _ ≤ ∑ _h : ChannelIx d.family, ENNReal.ofReal prefactor * (ENNReal.ofReal (weight d) * colour d) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have H := packet9_vacuumChildBirth_testedSum_le_of_labelSlices P Q j d owner h c k F A
            hb hκ hRate hWide hθ hθ' h₁ hΓ hM hScaled hζ hξ hmax (hSel d) hMarked hReg hTaylor
          refine H.trans_eq ?_
          have hEq : (((m+1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
              weight d * ((cΓ / c₁)^((1-θ)*(p : ℝ)) * s ^ (-(2*θ*(p : ℝ))))) =
              prefactor * weight d := by unfold prefactor; ring
          change ENNReal.ofReal _ * colour d = _
          rw [hEq, ENNReal.ofReal_mul hPre, mul_assoc]
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc
            _ = ENNReal.ofReal prefactor * (((Fintype.card (ChannelIx d.family) : ENNReal) *
                ENNReal.ofReal (weight d)) * colour d) := by ac_rfl
            _ = _ := by rw [hct]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl hSum

end TiltedIsing.Impl.RG.Weak51
end
