-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellBlock
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellCarry

/-! # The signed C.3 shell bound for replaced pinned inputs -/

public section

open Classical MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The signed difference of occupied native shell blocks with common covariance
is bounded by the retained-subset budget times the mass with one signed child
difference. The two families can be the native torus and wrapped plane inputs. -/
theorem nativeUVC3PinnedInputShellBlock_summedVariation_le
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (a : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    ∀ (_ho : ∀ i, 0 < F i + Q i ∧ Even (F i)) (K J : NativeUVC3PinnedBlockInputs b F Q),
      (∀ β i, IsFiniteMeasure (K β i).variation) →
      (∀ β i, IsFiniteMeasure (J β i).variation) →
      let W (β : ∀ i, Fin (F i) → Bool × Bool) (l i : Fin b) :=
        if i = l then K β i - J β i else if i < l then K β i else J β i
      let Z β := ∑ l, ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(W β l i).variation
      let U α := nativeUVC3PinnedInputShellBlock L hL (M+1) ((h : ℤ)-1) h S layout u α
      (∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        ((((L : ℂ)^2)⁻¹) • referenceUV_wrappedCoefficientReanchor L a (U α K - U α J)).variation) ≤
        ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
          ((r.factorial : ℝ) * (q.factorial : ℝ))) *
        (∑ β, Z β) * referenceUV_torusRetainedSubsetBudget F u.card (1000 * (2 : ℝ)^h) η := by
  classical
  intro b ι R Q F ho K J hK hJ W Z U
  have hb : 0 < b := Fintype.card_pos_iff.mpr ⟨⟨hS.choose,hS.choose_spec⟩⟩
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun a => u.orderEmbOfFin rfl a
  let C := -nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1)
  let D β κ (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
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
  have hblock (α) : U α K - U α J = w • ∑ β, ∑ κ, P α β κ := by
    rw [nativeUVC3PinnedInputShellBlock_sub_eq_sum L hL (M+1) ((h : ℤ)-1) h
      S layout u α K J hK hJ]
    let V (K' : NativeUVC3PinnedBlockInputs b F Q) (β : ∀ i, Fin (F i) → Bool × Bool)
        (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
      if hk : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hk
        if ∀ a, α a = β (e a).1 (e a).2.val then
          nativeUVC3PinnedInputPlacement L hL (M+1) ((h : ℤ)-1) h β κ e T E u (K' β)
        else 0
      else 0
    have hU (K' : NativeUVC3PinnedBlockInputs b F Q) : U α K' = w • ∑ β, ∑ κ, V K' β κ := by
      unfold U nativeUVC3PinnedInputShellBlock
      dsimp only
      rw [ite_eq_left ho]
      unfold w c
      rw [div_div]
      rfl
    change (∑ l, U α (fun β i => W β l i)) = _
    simp only [hU, ← Finset.smul_sum]
    apply congrArg (fun μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => w • μ)
    rw [Finset.sum_comm (f := fun (l : Fin b) (β : ∀ i, Fin (F i) → Bool × Bool) =>
      ∑ κ, V (fun β i => W β l i) β κ)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm (f := fun (l : Fin b) κ => V (fun β i => W β l i) β κ)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    unfold V P
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      by_cases hα : ∀ a, α a = β (referenceUV_placedSlotEquiv κ hk a).1
          (referenceUV_placedSlotEquiv κ hk a).2.val
      · simp only [ite_eq_left hα]
        rfl
      · simp only [ite_eq_right hα, Finset.sum_const_zero]
    · simp only [dite_eq_right hk, Finset.sum_const_zero]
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
          letI (i : Fin b) : Nonempty (Fin (F i) ⊕ Fin (Q i)) :=
            ⟨finSumFinEquiv.symm ⟨0, (ho i).1⟩⟩
          letI (i : Fin b) := hK β i
          letI (i : Fin b) := hJ β i
          have finiteW (l i : Fin b) : IsFiniteMeasure (W β l i).variation := by
            unfold W
            split
            · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
            · split <;> infer_instance
          have hcount (l : Fin b) := placedVariation_le_history hb L hL hL₁ M h hM Q F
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
            nativeUVC3PlacedCumulant_eq_zero_of_unbalanced L hL (M+1) C β κ E x hBal
          have hD : D β κ = 0 := by
            funext x
            simp only [D, hz x, map_zero, Pi.zero_apply]
          simp only [hD, VectorMeasure.withDensity_zero, VectorMeasure.map_zero,
            Finset.sum_const_zero, map_zero, VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]
      · simp [hα, pin]
    · simp [hk, pin]
  have hsum (α : Fin u.card → Bool × Bool) :
      (∫⁻ y, wt y ∂((((L : ℂ)^2)⁻¹ • pin (U α K - U α J))).variation) ≤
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
