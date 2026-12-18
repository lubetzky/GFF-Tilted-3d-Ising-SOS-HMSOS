-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumInheritedColor

import Mathlib.Tactic

/-! # Wick history and degree sum for inherited scalar rows -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- At a fixed source allocation and inherited mark, the complete sum
of vacuum colours, relative degrees, Wick histories and tested
positions costs the product of the incoming child budgets. -/
theorem packet9_vacuumInherited_allColors_le
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hH : Y.history (j + 1) = X.history (j + 1)) (hΓ' : Y.source (j + 1) = X.source (j + 1))
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M)
    (B : Fin (r + 1) → ENNReal) (hB : ∀ i, B i < ⊤) :
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I (d : SourceRGVacuumColorDatum (r + 1)) i :=
      Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let U i := if i = k then packet9RemainderCutoffKernel D F τ (keep i) (X.addressRemainderChange Y J)
      else packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i)
        (if i < k then Y.addressRemainder J else X.addressRemainder J)
    let ordinary i := Item5BranchPlacementLabel.emptyChildLabelMass X Y j F κ τ b (M * s) (keep i) k i (c i)
    let ζ := 1 + KernelChart.z H
    let a := Real.sqrt (cΓ / ‖ζ‖) / b
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    ζ ≠ 0 → 4 * a ≤ 1 / 2 →
    (∀ d (z : ∀ i, I d i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (keep i) k i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ (keep i) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family,
      ∑' (u : Pt) (z : ∀ i, I d i) (x : P),
        let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        Item5VacuumRootedLabel.parentMass X Y J d u v (κ + τ) *
          (∏ i, Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i)) *
          ∏ i, ‖A i (p.2.val i)‖ₑ) ≤
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, B i) := by
  intro J H s I P U ordinary ζ a p hζ ha hc hreg hTaylor hordinary hsource
  let lam := c₁ / cΓ
  let M' := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
  let mass (d : SourceRGVacuumColorDatum (r + 1)) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M' i (d.degree i) l else 0
  let C := ((m + 1).factorial : ℝ)⁻¹ *
    (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))
  let cost (d : SourceRGVacuumColorDatum (r + 1)) :=
    ((r + 1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, a ^ (d.degree i + 2)
  let price (d : SourceRGVacuumColorDatum (r + 1)) :=
    ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
      ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, a ^ (d.degree i + 2))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  have hprice (d : SourceRGVacuumColorDatum (r + 1)) :
      (Fintype.card (ChannelIx d.family) : ENNReal) * ENNReal.ofReal (cost d) = price d := by
    unfold cost price
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.card_eq_fintype_card]
    change _ = (Fintype.card (ChannelIx d.family) : ℝ) / _ * _ * _
    ring
  have hcount : (∑' d, price d * mass d) ≤
      ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, B i :=
    packet9_vacuumInheritedColor_count_of_coverMass owner U A ordinary
      (div_nonneg (Real.sqrt_nonneg _) hb.le) (div_nonneg h₁.le hΓ.le) ha hb hs B hB hordinary hsource
  calc
    _ ≤ ∑' d, ENNReal.ofReal C * (price d * mass d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      calc
        _ ≤ ∑ _ : ChannelIx d.family, ENNReal.ofReal C * ENNReal.ofReal (cost d) * mass d := by
          apply Finset.sum_le_sum
          intro h _
          have hh := packet9_vacuumInherited_testedSum_le_of_color X Y j d owner h c k F keep A
            hb hκ hRate hWide hθ hθ' h₁ hΓ hM hH hΓ' hg hζ (hc d) hreg hTaylor
          refine hh.trans_eq ?_
          rw [← ENNReal.ofReal_mul hC]
          change ENNReal.ofReal _ * mass d = ENNReal.ofReal (C * cost d) * mass d
          congr 2
          unfold C cost lam a s p ζ H J
          ac_rfl
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hprice]
          ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hcount _

end TiltedIsing.Impl.RG.Weak51
end
