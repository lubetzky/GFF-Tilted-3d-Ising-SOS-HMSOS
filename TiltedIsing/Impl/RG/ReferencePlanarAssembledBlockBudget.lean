-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActivePlacementBudget
public import TiltedIsing.Impl.RG.ReferencePlanarTestedBlockBudget
import Mathlib.Tactic

/-! # The explicit budget for one incoming block family -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

open scoped Classical in
/-- The block budget on the common pinned chart with exact polarization.
Only placements contributing to the BBF shell increment are counted. -/
@[expose] noncomputable def referencePlanar_p115_assembledBlockBudget
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {r q k d : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    ℝ≥0∞ :=
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
    let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
    let budget (β : ∀ i, Fin (F i) → Bool × Bool)
        (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
      if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
        if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ha : (∀ a, α a = β (e a).1 (e a).2.val) ∧
              (¬ ∀ i j, (κ i j).isSome) ∧
              firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
            let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) :=
              finSumFinEquiv.symm ⟨0, (hocc i).1⟩
            referencePlanar_p115_activePlacementBudget
              C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL N v M h σw δ
              R F Q χ' j₀ β κ E u ha.2.2 root
          else 0
        else 0
      else 0
    ENNReal.ofReal weight * ∑ β, ∑ κ, budget β κ

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Inactive placements contribute zero. The active placements contribute
the mixed input defect and the finite-size errors, summed with the exact
polarization factor of the shell block. -/
theorem referencePlanar_p115_torusBlockPair_sub_historyPair_le_of_finiteMass
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ c₂ ≤ cmax ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < Cmix ∧ 0 < Bmix ∧ 0 < κ₀ ∧
    ∀ {r q k d : ℕ} (w : ℝ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (_hL₁ : 1 ≤ L) (_hh : h ≤ M) (_hstop : cstar ≤ L * (2 : ℝ)^h)
    (_hσw : 0 < σw) (_hσws : σw ≤ (2 : ℝ)^h)
    (δ : ℝ) (_hδ : 0 ≤ δ) (_hδ₀ : δ ≤ κ₀) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q),
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
      layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    (∀ i (β : Fin (F i) → Bool × Bool) (j₀ : Fin (F i) ⊕ Fin (Q i)),
      (∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2) (fun k => σw • x k)
        ∂(referencePlanar_widthCoefficient (r := R i) w (χ' i) β h N j₀).variation) < ⊤) →
    ∀ (G : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ), Measurable G →
      (∀ x, ‖G x‖ₑ ≤ referenceUV_torusSteinerWeight (σw * L) δ
        (fun k => σw • x k)) →
    let block (l : ℤ) (a : ℕ) :=
      referenceUV_torusShellBlockContraction L hL M l a N v S layout χ u α
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, G x ∂[mul; wrap (wrap (block (h-1) 1 - block h 0))]) -
      referencePlanar_p115_blockHistoryPair w h N S layout hS χ u α j L G‖ₑ ≤
      referencePlanar_p115_assembledBlockBudget
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u α := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix, hκ₀, hplace⟩ :=
    referencePlanar_p115_activePlacement_error_of_weightedInputs cstar cmax hcstar hcmax
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, Cmix, Bmix, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hcap, hC₃, hB₃, hc₃, hCmix, hBmix, hκ₀, ?_⟩
  intro r q k d w L instL hL M h σw instScaled N hL₁ hh hstop hσw hσws δ hδ hδ₀ v hv S layout hS χ u α j
    b ι R Q F T χ' E hmass G hG hGw block wrap mul
  have : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  obtain ⟨K, hK, hweight⟩ :=
    referencePlanar_torusSteinerWeight_bounded (I := Fin u.card ⊕ Fin q) (σw * L) δ
  have hGb (x) : ‖G x‖ ≤ K := by
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [ofReal_norm]
    exact (hGw x).trans (hweight _)
  have hb : 0 < b := Fintype.card_pos_iff.mpr ⟨⟨hS.choose, hS.choose_spec⟩⟩
  letI (i : Fin b) : Nonempty (Fin (R i + Q i)) := ⟨⟨0, layout.occupied (ι i)⟩⟩
  let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
  let budget (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
      if hκ : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hκ
        if ha : (∀ a, α a = β (e a).1 (e a).2.val) ∧
            (¬ ∀ i j, (κ i j).isSome) ∧
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
              firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
          let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) :=
            finSumFinEquiv.symm ⟨0, (hocc i).1⟩
          referencePlanar_p115_activePlacementBudget
            C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL N v M h σw δ
            R F Q χ' j₀ β κ E u ha.2.2 root
        else 0
      else 0
    else 0
  unfold referencePlanar_p115_assembledBlockBudget
  apply referencePlanar_p115_torusBlockPair_sub_historyPair_le_of_activeBounds
    w L hL M h N v hv S layout hS χ u α j L G hG K hGb budget
  intro hocc β κ hκ e ha j₀ p
  dsimp only [budget]
  rw [dif_pos hocc, dif_pos hκ, dif_pos ha]
  exact hplace w N L hL hL₁ v hv M h σw hh hstop hσw hσws δ hδ hδ₀ hb R F Q χ' j₀ β κ e T E u j
    (fun i => (hocc i).2) ha.2.2 root (fun i => hmass i (β i) (j₀ i)) G hG hGw

end TiltedIsing.Impl.RG
