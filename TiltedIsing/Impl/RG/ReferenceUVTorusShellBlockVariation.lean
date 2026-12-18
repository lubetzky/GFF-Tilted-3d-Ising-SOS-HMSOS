-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
public import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellSingleVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedSingleVariation
import Mathlib.Tactic

/-! # Variation of the assembled pinned shell contraction -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private noncomputable def orderedBlockContraction
    {r q d b : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h k : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (R Q F : Fin b → ℕ) (χ' : ∀ i, Fin (Q i) → Bool)
    (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
    w • ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
        if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ∀ a, α a = β (e a).1 (e a).2.val then
            let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
            let τ := referenceUV_coefficientProduct (fun i =>
              referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M k n (j i))
            let D := fun (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) =>
              (monomialBasis d).coord u (gaussianCovarianceJointCumulant
                (-referenceUV_bandCovariance L hL h k M)
                (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
            (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
              (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
          else 0
        else 0
  else 0

/-- Incoming weighted masses with the actual compatible history count. -/
@[expose] noncomputable def referenceUV_torusOrderedBlockBudget
    {r q d b : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (R Q F : Fin b → ℕ) (χ' : ∀ i, Fin (Q i) → Bool)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (δ : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
    ENNReal.ofReal w * ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
        if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ∀ a, α a = β (e a).1 (e a).2.val then
            let role := referenceUV_torusPlacedRole β κ
            if hc : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
              let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F)
                (firstTreeBalancedRoleEnum role hc)
              let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
              let ω := fun i => referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h n (j i)
              ∑ T ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories T.toList A.blackVertex A.whiteVertex,
                (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(ω i).variation) *
                  η^(b-1) * ENNReal.ofReal ((1000 * (2 : ℝ)^h)^
                    (firstTreeRoleCount role .fastBlack - (b-1)))
            else 0
          else 0
        else 0
  else 0

/-- The finite majorant for one incoming family of the spatial shell
contraction. This is expressed on its actual colors and placements,
so the exterior labels have exactly the same support as the action. -/
@[expose] noncomputable def referenceUV_torusShellBlockBudget
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (δ : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let χ' (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  exact referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F χ' u α δ η

set_option backward.isDefEq.respectTransparency false in
private theorem orderedBlockVariation_le
    {r q d s : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (R Q F : Fin (s+1) → ℕ) (hocc₀ : ∀ i, 0 < R i + Q i)
    (χ' : ∀ i, Fin (Q i) → Bool) (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂((referenceUV_wrappedCoefficientReanchor L j
      (orderedBlockContraction (r := r) L hL M (h-1) h n v R Q F χ' T u α)).variation)) ≤
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
        referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F χ' u α δ η := by
  classical
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  unfold orderedBlockContraction referenceUV_torusOrderedBlockBudget
  dsimp only
  have hhstep : h - 1 + (↑(1 : ℕ) : ℤ) = h := by omega
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let w := (∏ i : Fin (s+1), ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  have hw : 0 ≤ w := by unfold w; positivity
  split_ifs with hocc
  swap
  · simp
  have ha (i : Fin (s+1)) : Nonempty (Fin (F i) ⊕ Fin (Q i)) :=
    ⟨finSumFinEquiv.symm ⟨0, (hocc i).1⟩⟩
  have hc (i : Fin (s+1)) : Nonempty (Fin (R i+Q i)) :=
    ⟨⟨0, hocc₀ i⟩⟩
  let a (i : Fin (s+1)) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
  let H := (volume : Measure (ReferenceUVSquareTorus L)) Set.univ
  let Wt := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let D (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card))
      (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL (h-1) h M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  let P (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ l, α l = β (e l).1 (e l).2.val then
        let τ := referenceUV_coefficientProduct (fun i =>
          referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h n (a i))
        (τ.withDensity (D β κ) (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let C (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) : ℝ≥0∞ :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ l, α l = β (e l).1 (e l).2.val then
        let role := referenceUV_torusPlacedRole β κ
        if hl : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
          let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F)
            (firstTreeBalancedRoleEnum role hl)
          let μ := fun i => referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h n (a i)
          ∑ S' ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S'.toList A.blackVertex A.whiteVertex,
            (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(μ i).variation) *
              η^s * ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(firstTreeRoleCount role .fastBlack - s))
        else 0
      else 0
    else 0
  have hterm (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :
      (∫⁻ y, Wt y ∂(referenceUV_wrappedCoefficientReanchor L j (P β κ)).variation) ≤ H * C β κ := by
    unfold P C
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dif_pos hk]
      let e := referenceUV_placedSlotEquiv κ hk
      by_cases hα : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
          (referenceUV_placedSlotEquiv κ hk l).2.val
      · simp only [if_pos hα]
        by_cases hl : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
        · simp only [dif_pos hl]
          have hp := referenceUV_torusShellPlacement_steinerVariation_le L hL hL₁ M h hh hM n
            v hv R Q F χ' β a κ e T u
            (u.orderEmbOfFin rfl) j (fun i => (hocc i).2) hl δ hδ η hη
          refine hp.trans_eq ?_
          simp only [Finset.mul_sum, H]
          exact Finset.sum_congr rfl (fun S' _ => Finset.sum_congr rfl (fun H' _ => by ac_rfl))
        · simp only [dif_neg hl]
          have hD : D β κ = 0 := by
            funext x
            have hz := referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced L hL M (h-1) 1 β κ E x hl
            rw [hhstep] at hz
            simp [D, hz]
          simp [hD, Wt, VectorMeasure.withDensity_zero]
      · simp [hα, e]
    · simp [hk]
  change (∫⁻ y, Wt y ∂(referenceUV_wrappedCoefficientReanchor L j
      (w • ∑ β, ∑ κ, P β κ)).variation) ≤ H * (ENNReal.ofReal w * ∑ β, ∑ κ, C β κ)
  have hreal (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
      w • μ = (w : ℂ) • μ := by
    ext T hT
    simp only [VectorMeasure.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hreal, referenceUV_wrappedCoefficientReanchor_smul, VectorMeasure.variation_smul, lintegral_smul_measure]
  change ‖(w : ℂ)‖ₑ * _ ≤ _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw, mul_left_comm H]
  apply mul_le_mul' le_rfl
  simp only [map_sum, Finset.mul_sum]
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ Wt).trans ?_
  refine Finset.sum_le_sum fun β _ => ?_
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ Wt).trans ?_
  exact Finset.sum_le_sum (fun κ _ => hterm β κ)

set_option backward.isDefEq.respectTransparency false in
/-- A whole block contraction has the finite BBF majorant after
pinning, including the factorials of the spatial shell identity. -/
theorem referenceUV_torusShellBlockContraction_steinerVariation_le
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂((((L : ℂ)^2)⁻¹ •
      referenceUV_wrappedCoefficientReanchor L j
        (referenceUV_torusShellBlockContraction L hL M (h-1) 1 n v S layout χ u α)).variation)) ≤
      referenceUV_torusShellBlockBudget L hL M h n v S layout χ u α δ η := by
  classical
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  apply referenceUV_weightedVariation_pinned_le L hL
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  change (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂((referenceUV_wrappedCoefficientReanchor L j
    (orderedBlockContraction (r := r) L hL M (h-1) (h-1+(↑(1 : ℕ) : ℤ)) n v
      R Q F χ' T u α)).variation)) ≤ (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
      referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F χ' u α δ η
  have hhstep : h - 1 + (↑(1 : ℕ) : ℤ) = h := by omega
  rw [hhstep]
  have ho (i : Fin b) : 0 < R i + Q i := layout.occupied (ι i)
  have hb : 0 < b := by
    dsimp only [b]
    rw [Fintype.card_coe]
    exact hS.card_pos
  clear_value T χ' F R Q ι b
  cases b with
  | zero => omega
  | succ s =>
    exact orderedBlockVariation_le (r := r) L hL hL₁ M h hh hM n v hv R Q F ho χ' T u α j δ hδ η hη

/-- The full pinned shell coefficient is bounded by the sum of
the finite block budgets at its actual joint order. -/
theorem referenceUV_torusCoefficient_steinerVariation_le_shellBudget
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let I := ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))
    let A := (Finset.univ : Finset I).powerset.filter (fun S =>
      referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
        referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))
    (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(referenceUV_torusCoefficient (r := r)
      L hL v χ α M (h-1) (1+n) j).variation) ≤
      ∑ S ∈ A.attach, referenceUV_torusShellBlockBudget L hL M h n v S.val
        (referenceUV_incomingBlockEnumeration S.val (Finset.mem_filter.mp S.property).2)
        χ u α δ η := by
  classical
  intro I A
  have hb : h - 1 + (↑(1 : ℕ) : ℤ) + (n : ℤ) ≤ M := by omega
  rw [referenceUV_torusCoefficient_eq_pinnedShellContraction L hL M (h-1) 1 n hb v hv χ u j α]
  unfold referenceUV_torusConnectedShellContraction
  simp only [map_sum, Finset.smul_sum]
  refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
  refine Finset.sum_le_sum fun S _ => ?_
  have hs := (Finset.mem_filter.mp S.property).2
  obtain ⟨l⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have hcard := referenceUV_incomingBlocks_filter_card_eq_one S.val hs l
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hcard
  have hne : S.val.Nonempty := ⟨T, Finset.filter_subset _ _ (by rw [hT]; exact Finset.mem_singleton_self _)⟩
  exact referenceUV_torusShellBlockContraction_steinerVariation_le L hL hL₁ M h hh
    (by omega) n v hv S.val hne (referenceUV_incomingBlockEnumeration S.val hs)
    χ u α j δ hδ η hη

set_option backward.isDefEq.respectTransparency false in
private theorem orderedSingleIncrement_colors_le
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (R Q F : Fin 1 → ℕ) (hocc₀ : ∀ i, 0 < R i + Q i)
    (χ' : ∀ i, Fin (Q i) → Bool) (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let c := ((R 0).factorial : ℝ) * ((Q 0).factorial : ℝ) /
      ((r.factorial : ℝ) * (q.factorial : ℝ))
    let W := if hocc : 0 < F 0 + Q 0 then
      ∑ β : Fin (F 0) → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := R 0) L hL v (χ' 0) β M h n
          (finSumFinEquiv.symm ⟨0,hocc⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (orderedBlockContraction (r := r) L hL M (h-1) h n v R Q F χ' T u α -
          orderedBlockContraction (r := r) L hL M h h n v R Q F χ' T u α))).variation)
        ≤ ENNReal.ofReal c * W * ENNReal.ofReal
          (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
  classical
  intro c W Γ
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  unfold orderedBlockContraction
  dsimp only
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · simp only [dite_eq_right hocc, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, zero_le]
  simp only [dite_eq_left hocc]
  have hocc' : 0 < F 0 + Q 0 := (hocc 0).1
  simp only [W, dite_eq_left hocc']
  haveI (i : Fin 1) : Nonempty (Fin (F i) ⊕ Fin (Q i)) := ⟨finSumFinEquiv.symm ⟨0,(hocc i).1⟩⟩
  haveI (i : Fin 1) : Nonempty (Fin (R i+Q i)) := ⟨⟨0,hocc₀ i⟩⟩
  let a (i : Fin 1) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
  let C := (volume : Measure (ReferenceUVSquareTorus L)) Set.univ
  let K (β : Fin (F 0) → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (referenceUV_torusCoefficient (r := R 0) L hL v (χ' 0) β M h n (a 0)).variation
  let V := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  let B (s : Finset (Fin (F 0))) : ℝ≥0∞ :=
    if 2 ≤ F 0-s.card then ENNReal.ofReal (Γ^(F 0-s.card)) else 0
  let P (l : ℤ) (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then
        let τ := referenceUV_coefficientProduct (fun i =>
          referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h n (a i))
        let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) := (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL l h M)
            (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
        (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let G (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then K (β 0) * B (referenceUV_placedSlots κ 0) else 0
    else 0
  have ht α β κ : (∫⁻ y, V y ∂(referenceUV_wrappedCoefficientReanchor L j
      (P (h-1) α β κ - P h α β κ)).variation) ≤ C * G α β κ := by
    unfold P G
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      let e := referenceUV_placedSlotEquiv κ hk
      by_cases hc : ∀ j, α j = β (e j).1 (e j).2.val
      · have hc' := hc
        unfold e at hc'
        simp only [ite_eq_left hc']
        have hB := referenceUV_torusSinglePlacement_increment_le L hL hL₁ M h hh hM n v hv
          R Q F χ' β a κ e T u (fun l => u.orderEmbOfFin rfl l) j (fun i => (hocc i).2)
          δ hδ η hη
        have hc : (referenceUV_placedSlots κ 0).card = u.card := by
          have he := Fintype.card_congr e
          simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
        simpa only [B, C, K, V, Γ, hc, mul_ite, mul_zero, mul_assoc] using hB
      · simp [hc, e]
    · simp [hk]
  let coef := c / (u.card.factorial : ℝ)
  have hw : 0 ≤ coef := by unfold coef c; positivity
  have hy α : (∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (coef • ∑ β, ∑ κ, (P (h-1) α β κ - P h α β κ)))).variation) ≤
        ENNReal.ofReal coef * ∑ β, ∑ κ, G α β κ := by
    apply referenceUV_weightedVariation_pinned_le L hL
    change (∫⁻ y, V y ∂(referenceUV_wrappedCoefficientReanchor L j
      (coef • ∑ β, ∑ κ, (P (h-1) α β κ - P h α β κ))).variation) ≤ _
    have hreal (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        coef • μ = (coef : ℂ) • μ := by
      ext A hA
      simp only [VectorMeasure.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hreal, referenceUV_wrappedCoefficientReanchor_smul,
      VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖(coef : ℂ)‖ₑ * _ ≤ _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw]
    simp only [map_sum]
    calc
      _ ≤ ENNReal.ofReal coef * ∑ β, ∑ κ, C * G α β κ := by
        refine mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_)
        refine Finset.sum_le_sum fun β _ => (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
        exact Finset.sum_le_sum fun κ _ => ht α β κ
      _ = _ := by unfold C; simp_rw [← Finset.mul_sum]; ac_rfl
  have hcoef : (∏ i : Fin 1, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ)) = coef := by
    rw [Fin.prod_univ_one]
    dsimp only [coef, c]
    rw [div_div]
  -- First remove the empty-shell term before passing to the placement majorant.
  simp only [hcoef]
  change (∑ α, ∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (coef • (∑ β, ∑ κ, P (h-1) α β κ) - coef • (∑ β, ∑ κ, P h α β κ)))).variation) ≤ _
  simp only [← smul_sub, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun α _ => hy α)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [show ∀ β, (∑ α, ∑ κ, G α β κ) = ∑ κ, ∑ α, G α β κ from fun _ => Finset.sum_comm]
  -- Each retained subset has exactly the outgoing factorial many placements.
  have hG (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ κ, ∑ α, G α β κ) = (u.card.factorial : ℝ≥0∞) *
        ∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K (β 0) * B s :=
    referenceUV_torusSinglePlacement_sum_colors β (fun s => K (β 0) * B s)
  simp_rw [hG]
  have hsum (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K (β 0) * B s) =
        K (β 0) * ENNReal.ofReal (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold B
    have H (s : Finset (Fin (F 0))) (hs : s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card) :
        s.card = u.card := (Finset.mem_powersetCard.mp hs).2
    rw [Finset.sum_congr rfl (fun s hs => by rw [H s hs]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    split_ifs with hgc
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    · simp
  simp_rw [hsum]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hw, div_mul_cancel₀ _ (by positivity : (u.card.factorial : ℝ) ≠ 0)]
  have hfields : (∑ β : ∀ i : Fin 1, Fin (F i) → Bool × Bool, K (β 0)) =
      ∑ β : Fin (F 0) → Bool × Bool, K β :=
    Fintype.sum_equiv (Equiv.piUnique (fun i => Fin (F i) → Bool × Bool)) _ _ (fun _ => rfl)
  rw [hfields]
  exact le_of_eq (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- One occupied block pays only the choices of its retained subset
and one Gram factor per contracted pair. The outgoing colors are
summed with the exterior factorial of the spatial contraction. -/
theorem referenceUV_torusShellSingleBlock_increment_colors_le
    {r q d B f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (hf : ∀ i : S, i.val.2.val = f)
    (hR : ∀ i : S, layout.couplingOrder i = r) (hQ : ∀ i : S, layout.sourceOrder i = q)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let W := if hj : 0 < f+q then
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ β M h n
          (finSumFinEquiv.symm ⟨0,hj⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          (referenceUV_torusShellBlockContraction L hL M (h-1) 1 n v S layout χ u α -
            referenceUV_torusShellBlockContraction L hL M h 0 n v S layout χ u α))).variation)
      ≤ W * ENNReal.ofReal (if 2 ≤ f-u.card then (f.choose u.card : ℝ)*Γ^(f-u.card) else 0) := by
  classical
  intro W Γ
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (χ : Fin q → Bool) (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  have hRT (i : Fin b) : R i = r := hR (ι i)
  have hQT (i : Fin b) : Q i = q := hQ (ι i)
  have hFT (i : Fin b) : F i = f := hf (ι i)
  have hocc (i : Fin b) : 0 < R i + Q i := layout.occupied (ι i)
  have hcol (χ : Fin q → Bool) (k : Fin q) :
      χ' χ (T k).1 (T k).2 = χ k := by
    let read (x : Σ i : S, Fin (layout.sourceOrder i)) := χ (layout.sourceLabels x.1 x.2)
    let p := Equiv.sigmaCongrLeft (β := fun i : S => Fin (layout.sourceOrder i)) ι
    change read (p (T k)) = χ k
    have hk : p (T k) = layout.sourceSlots k := p.apply_symm_apply _
    rw [hk]
    exact congrArg χ (layout.sourceSlots_label k)
  have hstep : h-1 + (↑(1 : ℕ) : ℤ) = h := by omega
  have hzero : h + (↑(0 : ℕ) : ℤ) = h := by simp
  change (∑ χ, ∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (orderedBlockContraction (r := r) L hL M (h-1) (h-1 + (↑(1 : ℕ) : ℤ)) n v R Q F (χ' χ) T u α -
          orderedBlockContraction (r := r) L hL M h (h + (↑(0 : ℕ) : ℤ)) n v R Q F (χ' χ) T u α))).variation)
      ≤ _
  rw [hstep, hzero]
  have hb : b = 1 := by simpa only [b, Fintype.card_coe] using hS
  clear_value b ι R Q F T χ'
  subst b
  have hR' : R = fun _ => r := funext hRT
  have hQ' : Q = fun _ => q := funext hQT
  have hF' : F = fun _ => f := funext hFT
  subst R Q F
  have hcol' : Function.Bijective (fun χ : Fin q → Bool => χ' χ 0) := by
    let p : (Σ _ : Fin 1, Fin q) ≃ Fin q :=
      { toFun := fun x => x.2
        invFun := fun i => ⟨0,i⟩
        left_inv := by rintro ⟨i,j⟩; rw [Subsingleton.elim i 0]
        right_inv := fun _ => rfl }
    let e := T.trans p
    have hχ (χ : Fin q → Bool) : χ' χ 0 = χ ∘ e.symm := by
      funext i
      have ht : T (e.symm i) = ⟨0,i⟩ := by
        apply p.injective
        exact e.apply_symm_apply i
      have hz := hcol χ (e.symm i)
      rw [ht] at hz
      exact hz
    simp_rw [hχ]
    exact (Equiv.arrowCongr e (Equiv.refl Bool)).bijective
  let he := Equiv.ofBijective _ hcol'
  refine (Finset.sum_le_sum fun χ _ => orderedSingleIncrement_colors_le (r := r) L hL hL₁
    M h hh hM n v hv _ _ _ hocc (χ' χ) T u j δ hδ η hη).trans ?_
  have hc : ((r.factorial : ℝ)*(q.factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ)) = 1 :=
    div_self (by positivity)
  simp only [hc, ENNReal.ofReal_one, one_mul, ← Finset.sum_mul]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  by_cases hpos : 0 < f+q
  · simp only [W, dite_eq_left hpos]
    let mass (c : Fin q → Bool) := ∑ β : Fin f → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v c β M h n
          (finSumFinEquiv.symm ⟨0,hpos⟩)).variation
    change (∑ χ, mass (χ' χ 0)) = ∑ χ, mass χ
    exact Fintype.sum_equiv he (fun χ => mass (χ' χ 0)) mass (fun _ => rfl)
  · simp only [W, dite_eq_right hpos, Finset.sum_const_zero]

/-- The variation budget for one ordered block family at two cutoffs.
The one differenced factor is measured after subtraction. Each other
factor is bounded by the sum of the two undifferenced masses. -/
@[expose] noncomputable def referenceUV_torusOrderedBlockDifferenceBudget
    {r q d b : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n n' : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (R Q F : Fin b → ℕ) (χ' : ∀ i, Fin (Q i) → Bool)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) (δ : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < F i+Q i ∧ Even (F i) then
      let a (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
      let K n (β : ∀ i, Fin (F i) → Bool × Bool) i :=
        referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h n (a i)
      let N n (β : ∀ i, Fin (F i) → Bool × Bool) i := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K n β i).variation
      let V (β : ∀ i, Fin (F i) → Bool × Bool) i :=
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K n β i - K n' β i).variation
      let W (β : ∀ i, Fin (F i) → Bool × Bool) := ∑ l : Fin b, ∏ i,
        if i = l then V β i else N n β i + N n' β i
      ENNReal.ofReal w * ∑ β, ∑ κ,
        referenceUV_torusPlacementHistoryBudget F (1000* (2 : ℝ)^h) η (W β) α β κ
    else 0

set_option backward.isDefEq.respectTransparency false in
private theorem orderedBlockDifference_variation_le
    {r q d s : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (R Q F : Fin (s+1) → ℕ) (hR : ∀ i, 0 < R i+Q i)
    (χ' : ∀ i, Fin (Q i) → Bool) (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂((((L : ℂ)^2)⁻¹ •
      referenceUV_wrappedCoefficientReanchor L j
      (orderedBlockContraction (r := r) L hL M (h-1) h n v R Q F χ' T u α -
       orderedBlockContraction (r := r) L hL M (h-1) h n' v R Q F χ' T u α))).variation) ≤
      referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q)
        L hL M h n n' v R Q F χ' u α δ η := by
  classical
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  unfold orderedBlockContraction referenceUV_torusOrderedBlockDifferenceBudget
  by_cases hocc : ∀ i, 0 < F i+Q i ∧ Even (F i)
  swap
  · simp only [dite_eq_right hocc, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero, lintegral_zero_measure, le_rfl]
  simp only [dite_eq_left hocc]
  let a (i : Fin (s+1)) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
  haveI (i : Fin (s+1)) : Nonempty (Fin (F i) ⊕ Fin (Q i)) := ⟨a i⟩
  haveI (i : Fin (s+1)) : Nonempty (Fin (R i+Q i)) := ⟨⟨0,hR i⟩⟩
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  let C := (volume : Measure (ReferenceUVSquareTorus L)) Set.univ
  let weight := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let I (i : Fin (s+1)) := (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ
  let col := ∀ i : Fin (s+1), Fin (F i) → Bool × Bool
  let place := ∀ i : Fin (s+1), Fin (F i) → Option (Fin u.card)
  let K n (β : col) i := referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h n (a i)
  let N n (β : col) i := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K n β i).variation
  let V (β : col) i := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K n β i - K n' β i).variation
  let W (β : col) := ∑ l : Fin (s+1), ∏ i, if i = l then V β i else N n β i + N n' β i
  let D (β : col) (κ : place) (x : ∀ i, I i) := (monomialBasis d).coord u
    (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1) h M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  let P n (β : col) (κ : place) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ l, α l = β (e l).1 (e l).2.val then
        let τ := referenceUV_coefficientProduct (fun i =>
          referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h n (a i))
        (τ.withDensity (D β κ) (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let G (β : col) (κ : place) := referenceUV_torusPlacementHistoryBudget F (1000*(2 : ℝ)^h) η (W β) α β κ
  have ht (β : col) (κ : place) : (∫⁻ y, weight y ∂(referenceUV_wrappedCoefficientReanchor L j
      (P n β κ - P n' β κ)).variation) ≤ C * G β κ := by
    unfold P G referenceUV_torusPlacementHistoryBudget
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      let e := referenceUV_placedSlotEquiv κ hk
      by_cases hc : ∀ l, α l = β (e l).1 (e l).2.val
      · have hc' := hc
        unfold e at hc'
        simp only [ite_eq_left hc']
        let role := referenceUV_torusPlacedRole β κ
        by_cases hl : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
        · have hl' := hl
          unfold role at hl'
          simp only [dite_eq_left hl']
          haveI (p : ℕ) (i : Fin (s+1)) : IsFiniteMeasure (K p β i).variation :=
            referenceUV_torusCoefficient_finiteVariation L hL v (χ' i) (β i) M h p (a i)
          have hrest (p : ℕ) : (fun i => referenceUV_torusRestoredCoefficient (r := R i) L hL v
              (χ' i) (β i) M h p (a i)) = fun i => referenceUV_restoreCoefficient L (K p β i) := by
            funext i
            exact referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv (χ' i) (β i) M h p (a i)
          rw [hrest n, hrest n']
          have hB := referenceUV_torusPlacedDifference_steinerVariation_le L hL hL₁ M h hh hM
            Q F (K n β) (K n' β) β κ e T u (fun l => u.orderEmbOfFin rfl l) j
            (fun i => (hocc i).2) hl δ hδ η hη
          refine hB.trans ?_
          let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F) (firstTreeBalancedRoleEnum role hl)
          let Γ := 1000*(2 : ℝ)^h
          let line := η^s * ENNReal.ofReal (Γ^(firstTreeRoleCount role .fastBlack-s))
          let Z (l : Fin (s+1)) := ∏ i, if i = l then V β i else N n β i + N n' β i
          have hW (l : Fin (s+1)) :
              (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
                  ((if l = i then K n β i - K n' β i else if i < l then K n β i else K n' β i)).variation) ≤ Z l := by
            unfold Z
            refine Finset.prod_le_prod' fun i _ => ?_
            by_cases he : l = i
            · subst i
              simp only [ite_true, V, le_rfl]
            · have he' : i ≠ l := Ne.symm he
              simp only [ite_eq_right he, ite_eq_right he']
              by_cases hlt : i < l
              · simp only [ite_eq_left hlt, N]
                exact self_le_add_right _ _
              · simp only [ite_eq_right hlt, N]
                exact self_le_add_left _ _
          calc
            _ ≤ ∑ l : Fin (s+1), ∑ S ∈ wickSpanningTrees, ∑ _ ∈
                compatibleContractionHistories S.toList A.blackVertex A.whiteVertex, C * (Z l * line) := by
              refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun H _ => ?_
              calc
                _ ≤ (Z l * (C * η^s)) * ENNReal.ofReal (Γ^(firstTreeRoleCount role .fastBlack-s)) :=
                  mul_le_mul' (mul_le_mul' (hW l) le_rfl) le_rfl
                _ = _ := by unfold line; ac_rfl
            _ = _ := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun H _ => ?_
              simp only [W, Z, C, line, Γ, Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul, mul_assoc, role]
        · have hl' := hl
          unfold role at hl'
          simp only [dite_eq_right hl']
          have hd : D β κ = 0 := by
            funext x
            have hz := referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced L hL M (h-1) 1 β κ E x hl
            rw [show h-1 + (↑(1 : ℕ) : ℤ) = h by omega] at hz
            simp [D, hz]
          simp [hd, VectorMeasure.withDensity_zero]
      · simp [hc, e]
    · simp [hk]
  change (∫⁻ y, weight y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (w • (∑ β, ∑ κ, P n β κ) - w • (∑ β, ∑ κ, P n' β κ)))).variation) ≤
      ENNReal.ofReal w * ∑ β, ∑ κ, G β κ
  simp only [← smul_sub, ← Finset.sum_sub_distrib]
  apply referenceUV_weightedVariation_pinned_le L hL
  have hreal (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) : w • μ = (w : ℂ) • μ := by
    ext S hS
    simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hreal, referenceUV_wrappedCoefficientReanchor_smul, VectorMeasure.variation_smul, lintegral_smul_measure]
  change ‖(w : ℂ)‖ₑ * _ ≤ _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by unfold w; positivity)]
  simp only [map_sum]
  calc
    _ ≤ ENNReal.ofReal w * ∑ β, ∑ κ, C * G β κ := by
      refine mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_)
      refine Finset.sum_le_sum fun β _ => (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
      exact Finset.sum_le_sum fun κ _ => ht β κ
    _ = _ := by unfold C; simp_rw [← Finset.mul_sum]; ac_rfl

/-- The finite cutoff-difference majorant of a compatible polarized
block family in the original, unordered carrier. -/
@[expose] noncomputable def referenceUV_torusShellBlockDifferenceBudget
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n n' : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (δ : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ := by
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let χ' (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  exact referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q) L hL M h n n' v R Q F χ' u α δ η

set_option backward.isDefEq.respectTransparency false in
/-- The actual spatial contribution of an incoming family satisfies
the marked difference estimate, after the common Haar area is removed. -/
theorem referenceUV_torusShellBlockContraction_difference_steinerVariation_le
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂((((L : ℂ)^2)⁻¹ •
      referenceUV_wrappedCoefficientReanchor L j
        (referenceUV_torusShellBlockContraction L hL M (h-1) 1 n v S layout χ u α -
          referenceUV_torusShellBlockContraction L hL M (h-1) 1 n' v S layout χ u α))).variation) ≤
      referenceUV_torusShellBlockDifferenceBudget L hL M h n n' v S layout χ u α δ η := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  let k := h-1+(↑(1 : ℕ) : ℤ)
  change (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂((((L : ℂ)^2)⁻¹ •
    referenceUV_wrappedCoefficientReanchor L j
      (orderedBlockContraction (r := r) L hL M (h-1) k n v R Q F χ' T u α -
        orderedBlockContraction (r := r) L hL M (h-1) k n' v R Q F χ' T u α))).variation) ≤
    referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q) L hL M h n n' v R Q F χ' u α δ η
  have hk : k = h := by unfold k; omega
  rw [hk]
  have hro (i : Fin b) : 0 < R i+Q i := layout.occupied (ι i)
  have hb : 0 < b := by simpa only [b, Fintype.card_coe] using hS.card_pos
  clear_value T χ' F R Q ι b
  cases b with
  | zero => omega
  | succ s =>
    exact orderedBlockDifference_variation_le (r := r) (s := s)
      L hL hL₁ M h hh hM n n' v hv R Q F hro χ' T u α j δ hδ η hη

set_option backward.isDefEq.respectTransparency false in
private theorem orderedSingleDifference_colors_le
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (R Q F : Fin 1 → ℕ) (hocc₀ : ∀ i, 0 < R i + Q i)
    (χ' : ∀ i, Fin (Q i) → Bool) (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let c := ((R 0).factorial : ℝ) * ((Q 0).factorial : ℝ) /
      ((r.factorial : ℝ) * (q.factorial : ℝ))
    let W := if hocc : 0 < F 0 + Q 0 then
      ∑ β : Fin (F 0) → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := R 0) L hL v (χ' 0) β M h n
          (finSumFinEquiv.symm ⟨0,hocc⟩) - referenceUV_torusCoefficient (r := R 0) L hL v (χ' 0) β M h n'
          (finSumFinEquiv.symm ⟨0,hocc⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        ((orderedBlockContraction (r := r) L hL M (h-1) h n v R Q F χ' T u α -
          orderedBlockContraction (r := r) L hL M h h n v R Q F χ' T u α) - (orderedBlockContraction (r := r) L hL M (h-1) h n' v R Q F χ' T u α -
          orderedBlockContraction (r := r) L hL M h h n' v R Q F χ' T u α)))).variation)
        ≤ ENNReal.ofReal c * W * ENNReal.ofReal
          (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
  classical
  intro c W Γ
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  unfold orderedBlockContraction
  dsimp only
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · simp only [dite_eq_right hocc, sub_self, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, zero_le]
  simp only [dite_eq_left hocc]
  have hocc' : 0 < F 0 + Q 0 := (hocc 0).1
  simp only [W, dite_eq_left hocc']
  haveI (i : Fin 1) : Nonempty (Fin (F i) ⊕ Fin (Q i)) := ⟨finSumFinEquiv.symm ⟨0,(hocc i).1⟩⟩
  haveI (i : Fin 1) : Nonempty (Fin (R i+Q i)) := ⟨⟨0,hocc₀ i⟩⟩
  let a (i : Fin 1) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
  let C := (volume : Measure (ReferenceUVSquareTorus L)) Set.univ
  let K (β : Fin (F 0) → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (referenceUV_torusCoefficient (r := R 0) L hL v (χ' 0) β M h n (a 0) -
        referenceUV_torusCoefficient (r := R 0) L hL v (χ' 0) β M h n' (a 0)).variation
  let V := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  let B (s : Finset (Fin (F 0))) : ℝ≥0∞ :=
    if 2 ≤ F 0-s.card then ENNReal.ofReal (Γ^(F 0-s.card)) else 0
  let P (n₀ : ℕ) (l : ℤ) (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then
        let τ := referenceUV_coefficientProduct (fun i =>
          referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h n₀ (a i))
        let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) := (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL l h M)
            (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
        (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let G (α : Fin u.card → Bool × Bool)
      (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool)
      (κ : ∀ i : Fin 1, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ j, α j = β (e j).1 (e j).2.val then K (β 0) * B (referenceUV_placedSlots κ 0) else 0
    else 0
  have ht α β κ : (∫⁻ y, V y ∂(referenceUV_wrappedCoefficientReanchor L j
      ((P n (h-1) α β κ - P n h α β κ) - (P n' (h-1) α β κ - P n' h α β κ))).variation) ≤ C * G α β κ := by
    unfold P G
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      let e := referenceUV_placedSlotEquiv κ hk
      by_cases hc : ∀ j, α j = β (e j).1 (e j).2.val
      · have hc' := hc
        unfold e at hc'
        simp only [ite_eq_left hc']
        let incoming (cut : ℕ) (i : Fin 1) :=
          referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h cut (a i)
        letI (cut : ℕ) (i : Fin 1) : IsFiniteMeasure (incoming cut i).variation :=
          referenceUV_torusCoefficient_finiteVariation L hL v (χ' i) (β i) M h cut (a i)
        have H (cut : ℕ) (i : Fin 1) :
            referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M h cut (a i) =
            referenceUV_restoreCoefficient L (incoming cut i) :=
          referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL v hv (χ' i) (β i) M h cut (a i)
        simp_rw [H]
        have hB := referenceUV_torusSinglePlacement_cutoffDifference_le L hL hL₁ M h hh hM
          Q F (incoming n) (incoming n') β κ e T u (fun l => u.orderEmbOfFin rfl l) j
          (fun i => (hocc i).2) δ hδ η hη
        have hc : (referenceUV_placedSlots κ 0).card = u.card := by
          have he := Fintype.card_congr e
          simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
        simpa only [B, C, K, V, Γ, hc, mul_ite, mul_zero, mul_assoc, incoming] using hB
      · simp [hc, e]
    · simp [hk]
  let coef := c / (u.card.factorial : ℝ)
  have hw : 0 ≤ coef := by unfold coef c; positivity
  have hy α : (∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (coef • ∑ β, ∑ κ, ((P n (h-1) α β κ - P n h α β κ) - (P n' (h-1) α β κ - P n' h α β κ))))).variation) ≤
        ENNReal.ofReal coef * ∑ β, ∑ κ, G α β κ := by
    apply referenceUV_weightedVariation_pinned_le L hL
    change (∫⁻ y, V y ∂(referenceUV_wrappedCoefficientReanchor L j
      (coef • ∑ β, ∑ κ, ((P n (h-1) α β κ - P n h α β κ) - (P n' (h-1) α β κ - P n' h α β κ)))).variation) ≤ _
    have hreal (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        coef • μ = (coef : ℂ) • μ := by
      ext A hA
      simp only [VectorMeasure.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hreal, referenceUV_wrappedCoefficientReanchor_smul,
      VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖(coef : ℂ)‖ₑ * _ ≤ _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw]
    simp only [map_sum]
    calc
      _ ≤ ENNReal.ofReal coef * ∑ β, ∑ κ, C * G α β κ := by
        refine mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_)
        refine Finset.sum_le_sum fun β _ => (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
        exact Finset.sum_le_sum fun κ _ => ht α β κ
      _ = _ := by unfold C; simp_rw [← Finset.mul_sum]; ac_rfl
  have hcoef : (∏ i : Fin 1, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ)) = coef := by
    rw [Fin.prod_univ_one]
    dsimp only [coef, c]
    rw [div_div]
  -- First remove the empty-shell term before passing to the placement majorant.
  simp only [hcoef]
  change (∑ α, ∫⁻ y, V y ∂((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    ((coef • (∑ β, ∑ κ, P n (h-1) α β κ) - coef • (∑ β, ∑ κ, P n h α β κ)) - (coef • (∑ β, ∑ κ, P n' (h-1) α β κ) - coef • (∑ β, ∑ κ, P n' h α β κ))))).variation) ≤ _
  simp only [← smul_sub, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun α _ => hy α)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [show ∀ β, (∑ α, ∑ κ, G α β κ) = ∑ κ, ∑ α, G α β κ from fun _ => Finset.sum_comm]
  -- Each retained subset has exactly the outgoing factorial many placements.
  have hG (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ κ, ∑ α, G α β κ) = (u.card.factorial : ℝ≥0∞) *
        ∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K (β 0) * B s :=
    referenceUV_torusSinglePlacement_sum_colors β (fun s => K (β 0) * B s)
  simp_rw [hG]
  have hsum (β : ∀ i : Fin 1, Fin (F i) → Bool × Bool) :
      (∑ s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card, K (β 0) * B s) =
        K (β 0) * ENNReal.ofReal (if 2 ≤ F 0-u.card then ((F 0).choose u.card : ℝ)*Γ^(F 0-u.card) else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold B
    have H (s : Finset (Fin (F 0))) (hs : s ∈ (Finset.univ : Finset (Fin (F 0))).powersetCard u.card) :
        s.card = u.card := (Finset.mem_powersetCard.mp hs).2
    rw [Finset.sum_congr rfl (fun s hs => by rw [H s hs]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    split_ifs with hgc
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    · simp
  simp_rw [hsum]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hw, div_mul_cancel₀ _ (by positivity : (u.card.factorial : ℝ) ≠ 0)]
  have hfields : (∑ β : ∀ i : Fin 1, Fin (F i) → Bool × Bool, K (β 0)) =
      ∑ β : Fin (F 0) → Bool × Bool, K β :=
    Fintype.sum_equiv (Equiv.piUnique (fun i => Fin (F i) → Bool × Bool)) _ _ (fun _ => rfl)
  rw [hfields]
  exact le_of_eq (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- One occupied block pays only the choices of its retained subset
and one Gram factor per contracted pair. The outgoing colors are
summed with the exterior factorial of the spatial contraction. -/
theorem referenceUV_torusShellSingleBlock_cutoffDifference_colors_le
    {r q d B f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (hf : ∀ i : S, i.val.2.val = f)
    (hR : ∀ i : S, layout.couplingOrder i = r) (hQ : ∀ i : S, layout.sourceOrder i = q)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let W := if hj : 0 < f+q then
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ β M h n
          (finSumFinEquiv.symm ⟨0,hj⟩) - referenceUV_torusCoefficient (r := r) L hL v χ β M h n'
          (finSumFinEquiv.symm ⟨0,hj⟩)).variation
      else 0
    let Γ := Real.sqrt (1000 * (2 : ℝ)^h)
    (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
          ((referenceUV_torusShellBlockContraction L hL M (h-1) 1 n v S layout χ u α -
            referenceUV_torusShellBlockContraction L hL M h 0 n v S layout χ u α) - (referenceUV_torusShellBlockContraction L hL M (h-1) 1 n' v S layout χ u α -
            referenceUV_torusShellBlockContraction L hL M h 0 n' v S layout χ u α)))).variation)
      ≤ W * ENNReal.ofReal (if 2 ≤ f-u.card then (f.choose u.card : ℝ)*Γ^(f-u.card) else 0) := by
  classical
  intro W Γ
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (χ : Fin q → Bool) (i : Fin b) : Fin (Q i) → Bool := χ ∘ layout.sourceLabels (ι i)
  have hRT (i : Fin b) : R i = r := hR (ι i)
  have hQT (i : Fin b) : Q i = q := hQ (ι i)
  have hFT (i : Fin b) : F i = f := hf (ι i)
  have hocc (i : Fin b) : 0 < R i + Q i := layout.occupied (ι i)
  have hcol (χ : Fin q → Bool) (k : Fin q) :
      χ' χ (T k).1 (T k).2 = χ k := by
    let read (x : Σ i : S, Fin (layout.sourceOrder i)) := χ (layout.sourceLabels x.1 x.2)
    let p := Equiv.sigmaCongrLeft (β := fun i : S => Fin (layout.sourceOrder i)) ι
    change read (p (T k)) = χ k
    have hk : p (T k) = layout.sourceSlots k := p.apply_symm_apply _
    rw [hk]
    exact congrArg χ (layout.sourceSlots_label k)
  have hstep : h-1 + (↑(1 : ℕ) : ℤ) = h := by omega
  have hzero : h + (↑(0 : ℕ) : ℤ) = h := by simp
  change (∑ χ, ∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        ((orderedBlockContraction (r := r) L hL M (h-1) (h-1 + (↑(1 : ℕ) : ℤ)) n v R Q F (χ' χ) T u α -
          orderedBlockContraction (r := r) L hL M h (h + (↑(0 : ℕ) : ℤ)) n v R Q F (χ' χ) T u α) - (orderedBlockContraction (r := r) L hL M (h-1) (h-1 + (↑(1 : ℕ) : ℤ)) n' v R Q F (χ' χ) T u α -
          orderedBlockContraction (r := r) L hL M h (h + (↑(0 : ℕ) : ℤ)) n' v R Q F (χ' χ) T u α)))).variation)
      ≤ _
  rw [hstep, hzero]
  have hb : b = 1 := by simpa only [b, Fintype.card_coe] using hS
  clear_value b ι R Q F T χ'
  subst b
  have hR' : R = fun _ => r := funext hRT
  have hQ' : Q = fun _ => q := funext hQT
  have hF' : F = fun _ => f := funext hFT
  subst R Q F
  have hcol' : Function.Bijective (fun χ : Fin q → Bool => χ' χ 0) := by
    let p : (Σ _ : Fin 1, Fin q) ≃ Fin q :=
      { toFun := fun x => x.2
        invFun := fun i => ⟨0,i⟩
        left_inv := by rintro ⟨i,j⟩; rw [Subsingleton.elim i 0]
        right_inv := fun _ => rfl }
    let e := T.trans p
    have hχ (χ : Fin q → Bool) : χ' χ 0 = χ ∘ e.symm := by
      funext i
      have ht : T (e.symm i) = ⟨0,i⟩ := by
        apply p.injective
        exact e.apply_symm_apply i
      have hz := hcol χ (e.symm i)
      rw [ht] at hz
      exact hz
    simp_rw [hχ]
    exact (Equiv.arrowCongr e (Equiv.refl Bool)).bijective
  let he := Equiv.ofBijective _ hcol'
  refine (Finset.sum_le_sum fun χ _ => orderedSingleDifference_colors_le (r := r) L hL hL₁
    M h hh hM n n' v hv _ _ _ hocc (χ' χ) T u j δ hδ η hη).trans ?_
  have hc : ((r.factorial : ℝ)*(q.factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ)) = 1 :=
    div_self (by positivity)
  simp only [hc, ENNReal.ofReal_one, one_mul, ← Finset.sum_mul]
  refine mul_le_mul' (le_of_eq ?_) le_rfl
  by_cases hpos : 0 < f+q
  · simp only [W, dite_eq_left hpos]
    let mass (c : Fin q → Bool) := ∑ β : Fin f → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v c β M h n
          (finSumFinEquiv.symm ⟨0,hpos⟩) - referenceUV_torusCoefficient (r := r) L hL v c β M h n'
          (finSumFinEquiv.symm ⟨0,hpos⟩)).variation
    change (∑ χ, mass (χ' χ 0)) = ∑ χ, mass χ
    exact Fintype.sum_equiv he (fun χ => mass (χ' χ 0)) mass (fun _ => rfl)
  · simp only [W, dite_eq_right hpos, Finset.sum_const_zero]

end TiltedIsing.Impl.RG
