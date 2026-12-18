-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTestedBlockSum
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Testing a finite torus block on its active placements -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

open scoped Classical in
/-- The normalized test of an actual torus block difference in the
finite active-placement expansion. Its signed output is wrapped twice
to match the common fixed chart used in the planar history identity. -/
@[expose] noncomputable def referencePlanar_p115_activePlacementPair
    {b d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (R F Q : Fin b → ℕ) [∀ i, Nonempty (Fin (R i+Q i))]
    (χ' : ∀ i, Fin (Q i) → Bool) (j₀ : ∀ i, Fin (F i) ⊕ Fin (Q i))
    (T : Fin q ≃ Σ i, Fin (Q i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (L₀ : ℝ) [Fact (0 < L₀)]
    (Ftest : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) : ℂ :=
    let mul := ContinuousLinearMap.mul ℝ ℂ
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_torusRestoredCoefficient (r := R i)
      L hL v (χ' i) (β i) M h N (j₀ i))
    let density (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL (h-1) h M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let ν := (τ.withDensity density mul).map
      (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let outer := referenceUV_wrappedCoefficientReanchor L₀ j
    ((L : ℂ)^2)⁻¹ * ∫ᵛ x, Ftest x ∂[mul; outer (wrap ν)]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Bounded measurable tests commute with the finite active-placement
sum of an actual torus shell block. The scalar polarization is kept
outside both placement sums. -/
theorem referencePlanar_p115_torusBlockPair_eq_activeSum
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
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
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    let block (l : ℤ) (a : ℕ) :=
      referenceUV_torusShellBlockContraction L hL M l a N v S layout χ u α
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let outer := referenceUV_wrappedCoefficientReanchor L₀ j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
    ((L : ℂ)^2)⁻¹ * (∫ᵛ x, Ftest x ∂[mul; outer (wrap (block (h-1) 1 - block h 0))]) =
    if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
      (weight : ℂ) * ∑ β : ∀ i, Fin (F i) → Bool × Bool,
        ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
          if hκ : referenceUV_hasUniquePlacementLabels κ then
            let e := referenceUV_placedSlotEquiv κ hκ
            if (∀ a, α a = β (e a).1 (e a).2.val) ∧
              (¬ ∀ i j, (κ i j).isSome) ∧
              firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
              let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) :=
                finSumFinEquiv.symm ⟨0, (hocc i).1⟩
              referencePlanar_p115_activePlacementPair L hL M h N v R F Q χ' j₀ T E u j β κ e L₀ Ftest
            else 0
          else 0
    else 0 := by
  classical
  intro b ι R Q F T χ' E weight block wrap outer mul
  letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
  have hb := referencePlanar_torusBlockDifference_eq_activePlacements
    L hL M h N v S layout hS χ u α
  dsimp only at hb
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  · rw [dite_eq_left hocc]
    let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let Words := ∀ i, Fin (F i) → Bool × Bool
    let Placements := ∀ i, Fin (F i) → Option (Fin u.card)
    let τ (β : Words) := referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := R i) L hL v
        (χ' i) (β i) M h N (j₀ i))
    let density (β : Words) (κ : Placements) (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL (h-1) h M)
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
          ((τ β).withDensity (density β κ) mul).map
            (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
        else 0
      else 0
    have hocc' : ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val := hocc
    have hblock : block (h-1) 1 - block h 0 = weight • ∑ β, ∑ κ, ν β κ := by
      have hbk := hb
      rw [dite_eq_left hocc'] at hbk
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
          · let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
            let basis := Module.Basis.ExteriorAlgebra
              (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
            have hd : (τ β).Integrable (density β κ) :=
              (referenceUV_torusShellPlacement_integrable L hL M (h-1) h N
                v hv R Q F χ' β j₀ κ E basis ((monomialBasis d).coord u)
                (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp)).2
            have := referenceUV_withComplexDensity_finiteVariation (τ β) (density β κ) hd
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
        simp only [A, ite_eq_left ha, referencePlanar_p115_activePlacementPair] <;> rfl
      · dsimp only [A] at ha
        simp only [A, ite_eq_right ha, map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
    · simp only [dite_eq_right hκ, map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]
  · rw [dite_eq_right hocc]
    have hocc' : ¬ ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val := hocc
    rw [dite_eq_right hocc'] at hb
    change ((L : ℂ)^2)⁻¹ * (∫ᵛ x, Ftest x ∂[mul; outer (wrap (block (h-1) 1 - block h 0))]) = 0
    rw [show block (h-1) 1 - block h 0 = 0 from hb]
    simp only [map_zero, VectorMeasure.integral_zero_vectorMeasure, mul_zero]

end TiltedIsing.Impl.RG
