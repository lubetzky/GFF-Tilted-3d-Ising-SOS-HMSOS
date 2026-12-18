-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellCarry
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient

/-! # Weighted bound for one occupied family of Appendix C.3 blocks -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem ofReal_div_factorial_cancel (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ENNReal.ofReal (c / n.factorial) * (n.factorial : ℝ≥0∞) = ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg hc (by positivity)),
    div_mul_cancel₀ _ (by positivity)]

private theorem placedVariation_le_history
    {b d f q : ℕ} (hb : 0 < b)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (Q F : Fin b → ℕ)
    [∀ i, Nonempty (Fin (F i) ⊕ Fin (Q i))]
    (K : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (F i) → Bool × Bool)
    (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (T : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (B : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (F i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F) (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ B
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
          (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let P := (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a P).variation) ≤
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
        ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
          (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation) *
            η^(b-1) * ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(firstTreeRoleCount role .fastBlack-(b-1))) := by
  obtain ⟨s, rfl⟩ : ∃ s, b = s+1 := ⟨b-1, by omega⟩
  have : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  refine (nativeUVC3ShellMixedPlacement_steinerVariation_le L hL hL₁ M h hM Q F K β κ e T u B a
    heven hc δ hδ η hη).trans_eq ?_
  simp only [Nat.add_sub_cancel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Summing the output colors of one occupied family cancels the outgoing
exterior factorial. The remaining count is the retained-subset
budget, with the actual transported upper-band coefficient at each vertex. -/
theorem nativeUVC3TopShellBlock_summedVariation_le
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (width : ℝ) (hw : 0 < width) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hv' : v = nativeUVTorusPotential L width hL hw)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (a : Fin u.card ⊕ Fin q)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let W (i : Fin b) (β : Fin (F i) → Bool × Bool) :=
      if hj : 0 < F i + Q i then
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (nativeUVC3TopCoefficient L width hL hw top h M (R i)
            (χ ∘ layout.sourceLabels (ι i)) β (finSumFinEquiv.symm ⟨0,hj⟩)).variation
      else 0
    (∑ α : Fin u.card → Bool × Bool, ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L a
        (nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h v S layout χ u α)).variation)) ≤
      ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ) * (q.factorial : ℝ))) *
      (∑ β : ∀ i, Fin (F i) → Bool × Bool, ∏ i, W i (β i)) *
      referenceUV_torusRetainedSubsetBudget F u.card (1000 * (2 : ℝ)^h) η := by
  classical
  intro b ι R Q F W
  subst v
  have hb : 0 < b := Fintype.card_pos_iff.mpr ⟨⟨hS.choose, hS.choose_spec⟩⟩
  haveI : Nonempty (Fin u.card ⊕ Fin q) := ⟨a⟩
  let c : ℝ := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let w := c / (u.card.factorial : ℝ)
  have hw' : 0 ≤ w := div_nonneg hc (by positivity)
  let wt := referenceUV_torusSteinerWeight (I := Fin u.card ⊕ Fin q) L δ
  let Γ : ℝ := 1000 * 2^h
  let Z (β : ∀ i, Fin (F i) → Bool × Bool) := ∏ i, W i (β i)
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · have hz (α : Fin u.card → Bool × Bool) :
        nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h
          (nativeUVTorusPotential L width hL hw) S layout χ u α = 0 := by
      unfold nativeUVC3TopShellBlockContraction
      dsimp only
      rw [dite_eq_right hocc]
    simp only [hz, map_zero, smul_zero, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, zero_le]
  let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(hocc i).1⟩
  let K (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b) :=
    nativeUVC3TopCoefficient L width hL hw top h M (R i)
      (χ ∘ layout.sourceLabels (ι i)) (β i) (j i)
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  haveI (i : Fin b) : Nonempty (Fin (R i + Q i)) := ⟨⟨0, layout.occupied (ι i)⟩⟩
  let P (α : Fin u.card → Bool × Bool) (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) :=
    if hk : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hk
      if ∀ l, α l = β (e l).1 (e l).2.val then
        let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K β i))
        let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
          (monomialBasis d).coord u
            (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
              (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
        (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let pin := referenceUV_wrappedCoefficientReanchor L a
  let H := (volume : Measure (ReferenceUVSquareTorus L)) Set.univ
  let budget (α : Fin u.card → Bool × Bool) (β : ∀ i, Fin (F i) → Bool × Bool)
      (κ : ∀ i, Fin (F i) → Option (Fin u.card)) : ℝ≥0∞ :=
    referenceUV_torusPlacementHistoryBudget F Γ η (Z β) α β κ
  have hBlock (α : Fin u.card → Bool × Bool) :
      nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h
        (nativeUVTorusPotential L width hL hw) S layout χ u α =
      w • ∑ β, ∑ κ, P α β κ := by
    unfold nativeUVC3TopShellBlockContraction
    dsimp only
    rw [dite_eq_left hocc]
    change _ • _ = _
    have hfact : (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ)) = w := (div_div _ _ _).symm
    rw [hfact]
    apply congrArg (fun p : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => w • p)
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
    unfold P
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      by_cases hα : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
          (referenceUV_placedSlotEquiv κ hk l).2.val
      · simp only [ite_eq_left hα]
        have heq : (fun i : Fin b => nativeUVC3TopFullCoefficient (r := R i) L hL
            (nativeUVTorusPotential L width hL hw) top h M
            (χ ∘ layout.sourceLabels (ι i)) (β i) (j i)) =
            fun i => referenceUV_restoreCoefficient L (K β i) := by
          funext i
          exact nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw hv top h M
            (χ ∘ layout.sourceLabels (ι i)) (β i) (j i)
        rw [heq]
        rfl
      · simp only [ite_eq_right hα]
    · simp only [dite_eq_right hk]
  have hterm α β κ : (∫⁻ y, wt y ∂(pin (P α β κ)).variation) ≤ H * budget α β κ := by
    unfold P budget referenceUV_torusPlacementHistoryBudget
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hk]
      by_cases hα : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
          (referenceUV_placedSlotEquiv κ hk l).2.val
      · simp only [ite_eq_left hα]
        by_cases hbal : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
        · simp only [dite_eq_left hbal]
          haveI (i : Fin b) : Nonempty (Fin (F i) ⊕ Fin (Q i)) := ⟨j i⟩
          letI (i : Fin b) : IsFiniteMeasure (K β i).variation :=
            topCoefficient_finiteVariation L hL width hw hv top h M
              (χ ∘ layout.sourceLabels (ι i)) (β i) (j i)
          have hp := placedVariation_le_history hb L hL hL₁ M h hM
            Q F (K β) β κ (referenceUV_placedSlotEquiv κ hk) T u
            (fun l => u.orderEmbOfFin rfl l) a (fun i => (hocc i).2) hbal δ hδ η hη
          have hW (i : Fin b) : W i (β i) =
              ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K β i).variation := by
            simp only [W, K, dite_eq_left (hocc i).1, j]
          simpa only [Z, hW] using hp
        · simp only [dite_eq_right hbal, mul_zero]
          have hz (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
            nativeUVC3PlacedCumulant_eq_zero_of_unbalanced L hL (M+1)
              (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1)) β κ E x hbal
          simp only [hz, map_zero]
          rw [show (fun _ : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ => (0 : ℂ)) = 0 from rfl,
            VectorMeasure.withDensity_zero, VectorMeasure.map_zero, map_zero,
            VectorMeasure.variation_zero, lintegral_zero_measure]
      · simp [hα, pin]
    · simp [hk, pin]
  have hsum (α : Fin u.card → Bool × Bool) :
      (∫⁻ y, wt y ∂((((L : ℂ)^2)⁻¹ • pin
        (nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h
          (nativeUVTorusPotential L width hL hw) S layout χ u α)).variation)) ≤
      ENNReal.ofReal w * ∑ β, ∑ κ, budget α β κ := by
    apply referenceUV_weightedVariation_pinned_le L hL
    rw [hBlock]
    have hreal (μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :
        w • μ = (w : ℂ) • μ := by
      ext A hA
      simp only [smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hreal]
    unfold pin
    rw [referenceUV_wrappedCoefficientReanchor_smul, VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖(w : ℂ)‖ₑ * _ ≤ H * _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw']
    simp only [map_sum]
    rw [mul_left_comm H]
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
