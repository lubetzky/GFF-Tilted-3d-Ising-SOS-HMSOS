-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlacementHistoryBudget
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputActivePair
import all TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import all TiltedIsing.Impl.Reference.NativeUVInputC3UnwrappedReserve
import all TiltedIsing.Impl.RG.ReferencePlanarTestedBlockBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusProductReanchor

/-! # Tested winding error on the occupied source-free blocks -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

open scoped Classical in
/-- The winding budget of a block sums only placements with an actual
contraction. Its incoming masses use the actual unwrapped plane children. -/
@[expose] noncomputable def nativeUVC3PlanarResidualBlockBudget
    {r k d : ℕ} (a : ℝ) (top : NativeUVC3TopDilation) (M h : ℕ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) k))
    (layout : ReferenceUVIncomingBlockEnumeration (r := r) (q := 0) S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (δ Γ : ℝ) (η E : ℝ≥0∞) : ℝ≥0∞ :=
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let G (i : Fin b) := (ι i).val.2.val
  let factor := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) * (u.card.factorial : ℝ))
  if hocc : ∀ i, 0 < G i + Q i ∧ Even (G i) then
    let j₀ (i : Fin b) : Fin (G i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let P (β : ∀ i, Fin (G i) → Bool × Bool) (i : Fin b) :=
      nativeUVC3TopPlaneCoefficient (r := R i) top a (h+1) M
        (Fin.elim0 ∘ layout.sourceLabels (ι i)) (β i) (j₀ i)
    ENNReal.ofReal factor * ∑ β, ∑ κ,
      if ¬ ∀ i j, (κ i j).isSome then
        referenceUV_torusPlacementHistoryBudget G Γ η
          (E * ∏ i, ∫⁻ x, referencePlanar_steinerWeight δ x ∂(P β i).variation) α β κ
      else 0
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- A common-input native block and its signed plane counterpart differ
by at most the winding budget with the retained-label count. -/
theorem nativeUVC3PinnedInputShellBlock_testedError_le (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ δ B C c : ℝ, 0 < δ ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ c ≤ cmax ∧
    ∀ {r k d : ℕ} (a L : ℝ) [Fact (0 < L)] (ha : 0 < a) (hL : 0 < L), 1 ≤ L →
    ∀ (top : NativeUVC3TopDilation) (M h : ℕ), h < M → ∀ (δ' : ℝ), 0 ≤ δ' → δ' ≤ δ →
    ∀ (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) k))
      (layout : ReferenceUVIncomingBlockEnumeration (r := r) (q := 0) S) (hS : S.Nonempty)
      (u : Finset (Fin (2*d))) (hu : Even u.card) (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin 0)
      (F : ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
      (K : ℝ) (hFb : ∀ x, ‖F x‖ ≤ K),
    (∀ x, ‖F x‖ₑ ≤ referenceUV_torusSteinerWeight L δ' x) →
    (∀ (i : S) (β : Fin i.val.2.val → Bool × Bool) (hp : 0 < i.val.2.val + layout.sourceOrder i),
      Even i.val.2.val →
      (∫⁻ x, referencePlanar_steinerWeight (δ'+c/2) x ∂
        (nativeUVC3TopPlaneCoefficient (r := layout.couplingOrder i) top a (h+1) M
          (Fin.elim0 ∘ layout.sourceLabels i) β (finSumFinEquiv.symm ⟨0, hp⟩)).variation) < ⊤) →
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let W := nativeUVC3PinnedWrappedPlaneInputs L a top (h+1) M
    let block (l : ℤ) :=
      nativeUVC3PinnedInputShellBlock L hL (M+1) l (h+1 : ℕ) S layout u α
        (fun β i => W (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (Fin.elim0 ∘ layout.sourceLabels (ι i)) (β i))
    ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_wrappedCoefficientReanchor L j (block h - block (h+1 : ℕ))]) -
      nativeUVC3PlanarShellBlockReadout a top M h S hS layout u α j L F hF K hFb‖ₑ ≤
      nativeUVC3PlanarResidualBlockBudget a top M h S layout u α (δ'+c/2) (10800 * (2 : ℝ)^(h+1))
        (ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))) (ENNReal.ofReal (B * Real.exp (-c*√(L/4)))) := by
  classical
  obtain ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, H⟩ :=
    nativeUVC3PinnedInputPlacement_error_le_historyBudget cmax hcmax
  refine ⟨δ, B, C, c, hδ, hB, hC, hc, hcap, ?_⟩
  intro r k d a L _ ha hL hside top M h hM δ' hδ' hsmall S layout hS u hu α j F hF K hFb hFw hmass b ι W block
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let G (i : Fin b) := (ι i).val.2.val
  let χ (i : Fin b) : Fin (Q i) → Bool := Fin.elim0 ∘ layout.sourceLabels (ι i)
  let g := u.orderEmbOfFin rfl
  let E (l : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (g l)
  let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) * (u.card.factorial : ℝ))
  have hw : 0 ≤ weight := by unfold weight; positivity
  let V (β : ∀ i, Fin (G i) → Bool × Bool) (i : Fin b) := W (R i) (Q i) (G i) (χ i) (β i)
  have hV β i : IsFiniteMeasure (V β i).variation :=
    nativeUVC3PinnedWrappedPlaneInputs_finite L a ha top (h+1) M (by omega) _ _ _ _ _
  have ht := nativeUVC3PinnedInputShellBlock_pair_eq_activeSum L hL (M+1) h (h+1 : ℕ)
    S layout hS u α j L F hF K hFb V hV
  dsimp only at ht
  rw [referenceUV_wrappedCoefficientReanchor_comp_of_even L hu] at ht
  unfold nativeUVC3PlanarShellBlockReadout nativeUVC3PlanarResidualBlockBudget
  dsimp only
  rw [ht]
  by_cases hocc : ∀ i, 0 < G i + Q i ∧ Even (G i)
  · let j₀ (i : Fin b) : Fin (G i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let P (β : ∀ i, Fin (G i) → Bool × Bool) (i : Fin b) :=
      nativeUVC3TopPlaneCoefficient (r := R i) top a (h+1) M (χ i) (β i) (j₀ i)
    have ho := hocc
    dsimp only [b, G, Q, ι] at ho
    simp only [ite_eq_left ho, dite_eq_left ho]
    refine polarizedSum_difference_le weight hw _ _ _ (fun β κ => ?_)
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      let e := referenceUV_placedSlotEquiv κ hk
      by_cases hactive : ¬ ∀ i j, (κ i j).isSome
      · simp only [ite_eq_left hactive]
        by_cases hcol : ∀ l, α l = β (e l).1 (e l).2.val
        · by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
              firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
          · have hact := And.intro hcol (And.intro hactive hb)
            have hca := And.intro hcol hactive
            dsimp only [e] at hact hca
            simp only [ite_eq_left hact, ite_eq_left hca, dite_eq_left hb,
              referenceUV_wrappedCoefficientReanchor_comp_of_even L hu]
            haveI (i : Fin b) : Nonempty (Fin (R i + Q i)) := ⟨⟨0, layout.occupied (ι i)⟩⟩
            haveI (i : Fin b) : IsFiniteMeasure (P β i).variation :=
              topPlaneCoefficient_finiteVariation a ha top (h+1) M (by omega) _ _ _
            let t : Fin 0 ≃ Σ i, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
            have hinput : V β = fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (P β i) := by
              funext i
              have hRq : 0 < R i + Q i := layout.occupied (ι i)
              simp only [V, W, P, j₀, nativeUVC3PinnedWrappedPlaneInputs, dite_eq_left (hocc i).1, ite_eq_left hRq]
            have htest := H L hL hside (M+1) h (by omega) δ' hδ' hsmall G Q (fun i => (hocc i).1)
              (P β) j₀ (fun i => nativeUVC3TopPlaneCoefficient_ae_pin top a (h+1) M (χ i) (β i) (j₀ i))
              β κ e t hk α hcol rfl g u j (fun i => (hocc i).2) hb F hF hFw
              (⟨0, by simpa only [b, Fintype.card_coe] using Finset.card_pos.mpr hS⟩)
              (fun i => hmass (ι i) (β i) (hocc i).1 (hocc i).2)
            rw [← hinput] at htest
            exact htest
          · simp only [hb, and_false, ite_false, dite_false, ite_self, sub_self, enorm_zero, zero_le]
        · have hn := hcol
          dsimp only [e] at hn
          simp only [hn, false_and, ite_false, sub_self, enorm_zero, zero_le]
      · simp only [hactive, and_false, false_and, ite_false, sub_self, enorm_zero, le_refl]
    · simp only [dite_eq_right hk, sub_self, enorm_zero, zero_le]
  · have ho := hocc
    dsimp only [b, G, Q, ι] at ho
    simp only [ite_eq_right ho, dite_eq_right ho, sub_self, enorm_zero, le_refl]

end TiltedIsing.Impl.Reference
