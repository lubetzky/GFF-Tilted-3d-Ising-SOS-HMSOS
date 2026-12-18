-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceSlices

import Mathlib.Tactic

/-! # All Wick colours at a scalar covariance birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The line and cofactor terms of the final scalar switch, summed over
the complete colours and histories at a fixed allocation. The reserve
pays for the covariance positions before the ordinary arity sum. -/
theorem packet9_vacuumCovarianceBirth_allColors_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M δ θ : ℝ}, 0 < b → 0 ≤ κ + τ →
    (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide → 0 ≤ κWide →
    0 ≤ θ → θ ≤ 1 → 0 < c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ δ →
    D.item5ShellControl (j+1) (P.oldPair (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (Q.oldPair (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (P.toPrimitive.paired (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (Q.toPrimitive.paired (j+1)) κWide c₁ cΓ M →
    P.RelativePairing Q (j+1) κWide c₁ cΓ M δ → 1 + (P.history (j+1)).2 ≠ 0 → 1 + (Q.history (j+1)).2 ≠ 0 →
    let J := j+1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let I (d : SourceRGVacuumColorDatum (r+1)) i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let N (d : SourceRGVacuumColorDatum (r+1)) (h : ChannelIx d.family) := vacuumPairs d - h.1.val.toList.length
    let V (d : SourceRGVacuumColorDatum (r+1)) (h : ChannelIx d.family) (z : ∀ i, I d i) (x : Space)
      (v : Fin h.1.val.toList.length ⊕ (Fin (N d h) × Fin (N d h))) : Item5VacuumRootedLabel d m :=
        ⟨owner, ⟨h, c, .inr v⟩, z, x⟩
    let s := infraredScale D.shell J
    let H : Hist J := fun a => Y.history a.val
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i) (Y.addressRemainder J)
    let ordinary i := emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (owner 0) i (c i)
    let ζ := 1 + (Q.history J).2
    let a := Real.sqrt ((max 1 (max ‖1 + (P.history J).2‖ ‖ζ‖) * cΓ) / ‖ζ‖) / b
    let activity := ‖ζ‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    4 * a ≤ 1 / 4 →
    (∀ d (z : ∀ i, I d i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (owner 0) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∀ (B : Fin (r+1) → ENNReal), (∀ i, B i < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun t => A (item5AllocationSlotsEquiv owner i t).val) κ b s ≤ B i) →
    (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' (u : Pt) (z : ∀ i, I d i) (x : Space),
      let pin := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      ∑ v, Item5VacuumRootedLabel.parentMass X Y J d u (V d h z x v) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y J d u (V d h z x v) F κ τ i (keep i)) *
        ∏ q, ‖A q (pin.2.val q)‖ₑ) ≤
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      (ENNReal.ofReal (C * activity) * (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, B i)) := by
  obtain ⟨C, hC, hCount⟩ := packet9_vacuumCovarianceColor_count_of_coverMass
  refine ⟨C, hC, ?_⟩
  intro D r m P Q j owner c F keep A κ τ b κWide c₁ cΓ M δ θ hb hκ hRate hWide hθ hθ'
    h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ J X Y I Space N V s H U ordinary ζ a activity p
    hReserve hSel hReg hTaylor B hB hOrd hTest
  let lam := c₁ / cΓ
  let mass := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
  let colour (d : SourceRGVacuumColorDatum (r+1)) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  let prefactor := ((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))
  let weight (d : SourceRGVacuumColorDatum (r+1)) :=
    ((r + 1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, a ^ (d.degree i + 2)
  let n (d : SourceRGVacuumColorDatum (r+1)) := r + (vacuumPairs d - r) ^ 2
  let counted (d : SourceRGVacuumColorDatum (r+1)) := ENNReal.ofReal ((n d : ℝ) *
    ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
      ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, a ^ (d.degree i + 2)))
  let factor := ENNReal.ofReal prefactor * ENNReal.ofReal activity
  have hAct : 0 ≤ activity := by unfold activity; positivity
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hPre : 0 ≤ prefactor := by unfold prefactor; positivity
  have hct (d : SourceRGVacuumColorDatum (r+1)) :
      (Fintype.card (ChannelIx d.family) : ENNReal) * ENNReal.ofReal ((n d : ℝ) * weight d) = counted d := by
    unfold counted weight
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.card_eq_fintype_card]
    ring
  have hSum := hCount owner U A ordinary (div_nonneg (Real.sqrt_nonneg _) hb.le)
    (div_nonneg h₁.le hΓ.le) hReserve hb
    hs B hB hOrd hTest
  calc
    _ ≤ ∑' d, factor * (counted d * colour d) := by
      apply ENNReal.tsum_le_tsum
      intro d
      calc
        _ ≤ ∑ _h : ChannelIx d.family, factor * (ENNReal.ofReal ((n d : ℝ) * weight d) * colour d) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have H := packet9_vacuumCovarianceBirth_testedMarkSum_le_of_labelSlices P Q j d owner h c F keep A
            hb hκ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ
            (hSel d) hReg hTaylor
          refine H.trans_eq ?_
          have hEq : (((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
              weight d * ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) =
              prefactor * weight d := by unfold prefactor; ring
          change ENNReal.ofReal (activity * n d) * ENNReal.ofReal _ * colour d = _
          rw [hEq, ENNReal.ofReal_mul hAct, ENNReal.ofReal_mul hPre,
            ENNReal.ofReal_mul (Nat.cast_nonneg (n d))]
          unfold factor
          ac_rfl
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc
            _ = factor * (((Fintype.card (ChannelIx d.family) : ENNReal) *
                ENNReal.ofReal ((n d : ℝ) * weight d)) * colour d) := by ac_rfl
            _ = _ := by rw [hct]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right hSum factor).trans_eq ?_
      change factor * (ENNReal.ofReal (C * (lam ^ r * (1/2 : ℝ)^r)) * ∏ i, B i) =
        ENNReal.ofReal prefactor *
          (ENNReal.ofReal (C * activity) * (ENNReal.ofReal (lam ^ r * (1/2 : ℝ)^r) * ∏ i, B i))
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
      unfold factor
      ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
