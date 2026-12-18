-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBlockPlacementLimit
public import TiltedIsing.Impl.RG.ReferencePlanarTestedActivePlacements
import Mathlib.Tactic

/-! # The planar history sum for an incoming block family -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Grassmann

open scoped Classical in
/-- The planar tested block readout uses the same polarization and active
placements as the torus shell difference. The root is chosen from the
occupied family, and the external order is fixed before the volume limit. -/
@[expose] noncomputable def referencePlanar_p115_blockHistoryPair
    {r q B d : ℕ} (w : ℝ) (h : ℤ) (N : ℕ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (Ftest : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) : ℂ :=
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
      layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
    letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
    if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
      (weight : ℂ) * ∑ β : ∀ i, Fin (F i) → Bool × Bool,
        ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
          if hκ : referenceUV_hasUniquePlacementLabels κ then
            let e := referenceUV_placedSlotEquiv κ hκ
            if ha : (∀ a, α a = β (e a).1 (e a).2.val) ∧
              (¬ ∀ i j, (κ i j).isSome) ∧
              firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
              let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) :=
                finSumFinEquiv.symm ⟨0, (hocc i).1⟩
              let p := (referencePlanar_placedHistory_externalOrder β κ ha.2.2 e).choose
              referencePlanar_p115_placementHistoryPair w h N R F Q j₀ χ' β κ T
                E u j ha.2.2 L₀ Ftest root p
            else 0
          else 0
    else 0

set_option backward.isDefEq.respectTransparency false in
/-- The normalized torus block difference tends to the finite planar
history sum for the same occupied block family. -/
theorem referencePlanar_p115_blockHistoryPair_tendsto
    {r q B d : ℕ} (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (N : ℕ)
    (hh : h + (N : ℤ) ≤ M)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (Ftest : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable Ftest)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖Ftest x‖ ≤ K) :
    let Rside (k : ℕ) := referencePlanar_side k / w
    let hR (k : ℕ) := div_pos (referencePlanar_side_pos k) hw
    let L (k : ℕ) := w * Rside k
    let hL (k : ℕ) := mul_pos hw (hR k)
    letI : ∀ k, Fact (0 < L k) := fun k => ⟨hL k⟩
    let v (k : ℕ) := referencePlanar_widthTorusPotential (Rside k) w (hR k) hw
    let block (k : ℕ) (l : ℤ) (s : ℕ) :=
      referenceUV_torusShellBlockContraction (L k) (hL k) M l s N (v k) S layout χ u α
    Tendsto (fun k => ((L k : ℂ)^2)⁻¹ *
       (∫ᵛ x, Ftest x ∂[ContinuousLinearMap.mul ℝ ℂ;
         referenceUV_wrappedCoefficientReanchor L₀ j
           (referenceUV_wrappedCoefficientReanchor (L k) j (block k (h-1) 1 - block k h 0))]))
      atTop (𝓝 (referencePlanar_p115_blockHistoryPair w h N S layout hS χ u α j L₀ Ftest)) := by
  classical
  intro Rside hR L hL v block
  letI : ∀ k, Fact (0 < L k) := fun k => ⟨hL k⟩
  unfold referencePlanar_p115_blockHistoryPair
  dsimp only
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
  letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
  have hb (k : ℕ) := referencePlanar_torusBlockDifference_eq_activePlacements
    (L k) (hL k) M h N (v k) S layout hS χ u α
  dsimp only at hb
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  · rw [dite_eq_left hocc]
    let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let Words := ∀ i, Fin (F i) → Bool × Bool
    let Placements := ∀ i, Fin (F i) → Option (Fin u.card)
    let A (β : Words) (κ : Placements) (e : Fin u.card ≃ Σ i, ↥(referenceUV_placedSlots κ i)) :=
      (∀ a, α a = β (e a).1 (e a).2.val) ∧
      (¬ ∀ i j, (κ i j).isSome) ∧
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
    let term (k : ℕ) (β : Words) (κ : Placements) :=
      if hκ : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hκ
        if A β κ e then
          referencePlanar_p115_activePlacementPair (L k) (hL k) M h N (v k) R F Q χ' j₀ T E u j
            β κ e L₀ Ftest
        else 0
      else 0
    let result (β : Words) (κ : Placements) :=
      if hκ : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hκ
        if ha : A β κ e then
          let p := (referencePlanar_placedHistory_externalOrder β κ ha.2.2 e).choose
          referencePlanar_p115_placementHistoryPair w h N R F Q j₀ χ' β κ T
            E u j ha.2.2 L₀ Ftest root p
        else 0
      else 0
    change Tendsto _ atTop (𝓝 ((weight : ℂ) * ∑ β, ∑ κ, result β κ))
    have hterm (β : Words) (κ : Placements) :
        Tendsto (fun k => term k β κ) atTop (𝓝 (result β κ)) := by
      by_cases hκ : referenceUV_hasUniquePlacementLabels κ
      · let e := referenceUV_placedSlotEquiv κ hκ
        by_cases ha : A β κ (referenceUV_placedSlotEquiv κ hκ)
        · let hp := referencePlanar_placedHistory_externalOrder β κ ha.2.2 e
          simpa only [term, result, dite_eq_left hκ, dite_eq_left ha, ite_eq_left ha,
            referencePlanar_p115_activePlacementPair]
            using referencePlanar_p115_blockPlacement_pair_tendsto w hw M h N hh
              R F Q j₀ χ' β κ e T E u j (fun i => (hocc i).2) ha.2.2 L₀
              Ftest hF K hK hFb root hp.choose hp.choose_spec
        · simpa only [term, result, dite_eq_left hκ, dite_eq_right ha, ite_eq_right ha] using
              (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
      · simpa only [term, result, dite_eq_right hκ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    have hsum := (tendsto_finsetSum Finset.univ fun β _ =>
      tendsto_finsetSum Finset.univ fun κ _ => hterm β κ).const_mul (weight : ℂ)
    refine hsum.congr' ?_
    obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
    letI : Fact (0 < Rside k) := ⟨hR k⟩
    have hv : Continuous (v k) := (hpot (Rside k) (hR k) ((one_le_div hw).2 hk)).continuous
    have ht := referencePlanar_p115_torusBlockPair_eq_activeSum (L k) (hL k) M h N (v k) hv
      S layout hS χ u α j L₀ Ftest hF K hFb
    dsimp only at ht
    have hocc' : ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val := hocc
    rw [dite_eq_left hocc'] at ht
    exact ht.symm
  · rw [dite_eq_right hocc]
    refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)).congr (fun k => ?_)
    have hocc' : ¬ ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val := hocc
    have hz : block k (h-1) 1 - block k h 0 = 0 := by
      have hbk := hb k
      rw [dite_eq_right hocc'] at hbk
      exact hbk
    simp only [hz, map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]

end TiltedIsing.Impl.RG
