-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputActiveBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferencePlanarTestedActivePlacements

/-! # Bounded tests of a common native block increment -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The bounded test of the common native block increment is the same
finite sum of balanced active placements, with its factorial normalization. -/
theorem nativeUVC3PinnedInputShellBlock_pair_eq_activeSum
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (lo hi : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q)
    (L₀ : ℝ) [Fact (0 < L₀)]
    (Ftest : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable Ftest)
    (K : ℝ) (hFb : ∀ x, ‖Ftest x‖ ≤ K) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
      layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
    ∀ V : NativeUVC3PinnedBlockInputs b F Q,
    (∀ β i, IsFiniteMeasure (V β i).variation) →
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    let block (l : ℤ) := nativeUVC3PinnedInputShellBlock L hL M l hi S layout u α V
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let outer := referenceUV_wrappedCoefficientReanchor L₀ j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    ((L : ℂ)^2)⁻¹ * (∫ᵛ x, Ftest x ∂[mul; outer (wrap (block lo - block hi))]) =
    if ∀ i, 0 < F i + Q i ∧ Even (F i) then
      (weight : ℂ) * ∑ β : ∀ i, Fin (F i) → Bool × Bool,
        ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
          if hκ : referenceUV_hasUniquePlacementLabels κ then
            let e := referenceUV_placedSlotEquiv κ hκ
            if (∀ a, α a = β (e a).1 (e a).2.val) ∧
              (¬ ∀ i j, (κ i j).isSome) ∧
              firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
              ((L : ℂ)^2)⁻¹ * ∫ᵛ x, Ftest x ∂[mul; outer (wrap
                (nativeUVC3PinnedInputPlacement L hL M lo hi β κ e T E u (V β)))]
            else 0
          else 0
    else 0 := by
  classical
  intro b ι R Q F T V hV E weight block wrap outer mul
  have hb := nativeUVC3PinnedInputShellBlock_sub_emptyBand L hL M lo hi S hS layout u α V
  dsimp only at hb
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  · rw [ite_eq_left hocc]
    let Words := ∀ i, Fin (F i) → Bool × Bool
    let Placements := ∀ i, Fin (F i) → Option (Fin u.card)
    let τ (β : Words) := referenceUV_coefficientProduct (fun i =>
      referenceUV_restoreCoefficient L (V β i))
    let density (β : Words) (κ : Placements) (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-nativeUVC3BandCovariance L hL lo hi M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let A (β : Words) (κ : Placements) (e : Fin u.card ≃ Σ i, ↥(referenceUV_placedSlots κ i)) :=
      (∀ a, α a = β (e a).1 (e a).2.val) ∧
      (¬ ∀ i j, (κ i j).isSome) ∧
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
    let ν (β : Words) (κ : Placements) :=
      if hκ : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hκ
        if A β κ e then
          nativeUVC3PinnedInputPlacement L hL M lo hi β κ e T E u (V β)
        else 0
      else 0
    have hocc' : ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val := hocc
    have hblock : block lo - block hi = weight • ∑ β, ∑ κ, ν β κ := by
      have hbk := hb
      rw [ite_eq_left hocc'] at hbk
      exact hbk
    rw [hblock]
    have hwsmul (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        outer (wrap (weight • μ)) = weight • outer (wrap μ) := by
      have hc (W : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
          (weight : ℂ) • W = weight • W := by
        ext s hs
        simp only [smul_apply, smul_eq_mul, Complex.real_smul]
      rw [← hc, referenceUV_wrappedCoefficientReanchor_smul,
        referenceUV_wrappedCoefficientReanchor_smul, hc]
    rw [hwsmul, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
    rw [mul_left_comm]
    have hI (β : Words) (κ : Placements) : (outer (wrap (ν β κ))).Integrable Ftest := by
      have hf : IsFiniteMeasure (ν β κ).variation := by
        unfold ν
        split
        · dsimp only
          split
          · letI (i : Fin b) : IsFiniteMeasure (V β i).variation := hV β i
            have hd : (τ β).Integrable (density β κ) :=
              referenceUV_torusRestoreProduct_integrable L (V β) (density β κ)
                (placedCumulant_continuous L hL M (-nativeUVC3BandCovariance L hL lo hi M)
                  β κ E ((monomialBasis d).coord u))
            have := referenceUV_withComplexDensity_finiteVariation (τ β) (density β κ) hd
            unfold nativeUVC3PinnedInputPlacement
            exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
          · rw [VectorMeasure.variation_zero]
            infer_instance
        · rw [VectorMeasure.variation_zero]
          infer_instance
      have hi : IsFiniteMeasure ((referenceUV_wrappedCoefficientReanchor L j (ν β κ)).variation) :=
        isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j (ν β κ))
      have : IsFiniteMeasure (outer (wrap (ν β κ))).variation :=
        isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L₀ j _)
      exact Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall hFb)
    simp only [map_sum]
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun β _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun κ _ => hI β κ))]
    simp_rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun κ _ => hI _ κ)]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun κ _ => ?_))
    unfold ν
    by_cases hκ : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hκ]
      let e := referenceUV_placedSlotEquiv κ hκ
      by_cases ha : A β κ (referenceUV_placedSlotEquiv κ hκ)
      · dsimp only [A] at ha
        simp only [A, ite_eq_left ha]
      · dsimp only [A] at ha
        simp only [A, ite_eq_right ha, map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
    · simp only [dite_eq_right hκ, map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
  · rw [ite_eq_right hocc]
    have hocc' : ¬ ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val := hocc
    rw [ite_eq_right hocc'] at hb
    change ((L : ℂ)^2)⁻¹ * (∫ᵛ x, Ftest x ∂[mul; outer (wrap (block lo - block hi))]) = 0
    rw [show block lo - block hi = 0 from hb]
    simp only [map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]

end TiltedIsing.Impl.Reference
