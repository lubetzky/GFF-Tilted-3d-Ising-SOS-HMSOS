-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockCutoffDifference
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellCarry

/-! # Summing the signed occupied-family C.3 shell difference over colors -/

public section

open Classical MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- On the common carrier of two transported cutoffs, the signed shell
difference for one occupied family has the retained-subset bound. The
absolute mass contains one signed difference of incoming coefficients
and the appropriate cutoff at every other vertex. -/
theorem nativeUVC3TopShellBlockDifference_summedVariation_le
    {r q B d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hM : h ≤ M')
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (a : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ η) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let v := nativeUVTorusPotential L width hL hw
    ∀ ho : ∀ i, 0 < F i + Q i ∧ Even (F i),
      let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(ho i).1⟩
      let K top M (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b) :=
        nativeUVC3TopCoefficient L width hL hw top h M (R i) (χ ∘ layout.sourceLabels (ι i)) (β i) (j i)
      let W (β : ∀ i, Fin (F i) → Bool × Bool) (l i : Fin b) :=
        if i = l then K top' M' β i - K top M β i
        else if i < l then K top' M' β i else K top M β i
      let Z β := ∑ l, ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(W β l i).variation
      let U top M α := nativeUVC3TopShellBlockContraction L hL top M (M'+1) ((h : ℤ)-1) h v S layout χ u α
      (∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹) • referenceUV_wrappedCoefficientReanchor L a (U top' M' α - U top M α)).variation) ≤
        ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
          ((r.factorial : ℝ) * (q.factorial : ℝ))) *
        (∑ β, Z β) * referenceUV_torusRetainedSubsetBudget F u.card (1000 * (2 : ℝ)^h) η := by
  classical
  intro b ι R Q F v ho j K W Z U
  have hb : 0 < b := Fintype.card_pos_iff.mpr ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun a => u.orderEmbOfFin rfl a
  let C := -nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M'+1)
  let D β κ (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (fun i => referenceUV_torusPlacedWord L hL (M'+1) β κ E i (x i)))
  let τ (β : ∀ i, Fin (F i) → Bool × Bool) l :=
    referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W β l i))
  let P (α : Fin u.card → Bool × Bool) (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ a, α a = β (e a).1 (e a).2.val then
        ∑ l, ((τ β l).withDensity (D β κ) (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let Area := (volume : Measure (ReferenceUVSquareTorus L)) Set.univ
  let pin := referenceUV_wrappedCoefficientReanchor L a
  let wt := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let Γ := 1000 * (2 : ℝ)^h
  let c : ℝ := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ))
  let w := c / (u.card.factorial : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hw' : 0 ≤ w := by dsimp [w]; positivity
  let budget (α : Fin u.card → Bool × Bool) (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    referenceUV_torusPlacementHistoryBudget F Γ η (Z β) α β κ
  have hblock (α) : U top' M' α - U top M α = w • ∑ β, ∑ κ, P α β κ := by
    have H := nativeUVC3TopShellBlockContraction_sub_eq_sum_differenced L width hL hw hv
      top top' M M' (M'+1) h ((h : ℤ)-1) S layout χ u α ho
    dsimp only at H
    have hwEq : (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ)) = w :=
      (div_div _ _ _).symm
    rw [← hwEq]
    exact H
  have hterm (α β κ) :
      (∫⁻ y, wt y ∂(pin (P α β κ)).variation) ≤ Area * budget α β κ := by
    unfold P budget referenceUV_torusPlacementHistoryBudget
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      by_cases hα : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
          (referenceUV_placedSlotEquiv κ hk l).2.val
      · simp only [ite_eq_left hα]
        by_cases hBal : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
        · simp only [dite_eq_left hBal, map_sum]
          refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
          have labels (i : Fin b) : Nonempty (Fin (R i + Q i)) := ⟨⟨0,layout.occupied (ι i)⟩⟩
          have occupied (i : Fin b) : Nonempty (Fin (F i) ⊕ Fin (Q i)) := ⟨j i⟩
          have finiteK (i : Fin b) : IsFiniteMeasure (K top M β i).variation :=
            topCoefficient_finiteVariation L hL width hw hv top h M _ _ _
          have finiteK' (i : Fin b) : IsFiniteMeasure (K top' M' β i).variation :=
            topCoefficient_finiteVariation L hL width hw hv top' h M' _ _ _
          have finiteW (l i : Fin b) : IsFiniteMeasure (W β l i).variation := by
            unfold W
            split
            · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
            · split <;> infer_instance
          have hcount (l : Fin b) := placedVariation_le_history hb L hL hL₁ M' h hM Q F
            (W β l) β κ (referenceUV_placedSlotEquiv κ hk) T u
            (fun i => u.orderEmbOfFin rfl i) a (fun i => (ho i).2) hBal δ hδ η hη
          refine (Finset.sum_le_sum fun l _ => hcount l).trans_eq ?_
          dsimp only [Z, Γ, Area]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun tree _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun hist _ => ?_
          rw [Finset.mul_sum]
        · simp only [dite_eq_right hBal, mul_zero]
          have hz (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
            nativeUVC3PlacedCumulant_eq_zero_of_unbalanced L hL (M'+1) C β κ E x hBal
          have hD : D β κ = 0 := by
            funext x
            simp only [D, hz x, map_zero, Pi.zero_apply]
          simp only [hD, VectorMeasure.withDensity_zero, VectorMeasure.map_zero,
            Finset.sum_const_zero, map_zero, VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]
      · simp [hα, pin]
    · simp [hk, pin]
  have hsum (α : Fin u.card → Bool × Bool) :
      (∫⁻ y, wt y ∂((((L : ℂ)^2)⁻¹ • pin (U top' M' α - U top M α))).variation) ≤
      ENNReal.ofReal w * ∑ β, ∑ κ, budget α β κ := by
    apply referenceUV_weightedVariation_pinned_le L hL
    rw [hblock]
    have hreal (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) : w • μ = (w : ℂ) • μ := by
      ext A hA
      simp only [smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hreal]
    unfold pin
    rw [referenceUV_wrappedCoefficientReanchor_smul, VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖(w : ℂ)‖ₑ * _ ≤ Area * _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw']
    simp only [map_sum]
    rw [mul_left_comm Area]
    apply mul_le_mul' le_rfl
    simp only [Finset.mul_sum]
    refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
    refine Finset.sum_le_sum fun β _ => (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
    exact Finset.sum_le_sum fun κ _ => hterm α β κ
  refine (Finset.sum_le_sum fun α _ => hsum α).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul' le_rfl (referenceUV_torusPlacementHistoryBudget_sum_colors F Γ η Z)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ofReal_div_factorial_cancel c hc]

end TiltedIsing.Impl.Reference
