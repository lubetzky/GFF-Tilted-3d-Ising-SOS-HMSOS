-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellCarry
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarryAssembly
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellSingleVariation

/-! # Unary contraction of a transported C.3 shell -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The unary C.3 shell increment has no contribution unless at least
one pair is integrated. In a balanced placement each integrated pair
costs one Gram factor. The estimate is pinned at the chosen output slot. -/
theorem nativeUVC3ShellUnaryPlacement_increment_le
    {d t q : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (Q F : Fin 1 → ℕ) [∀ i, Nonempty (Fin (F i) ⊕ Fin (Q i))]
    (K : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (s : Fin q ≃ Σ i, Fin (Q i))
    (u : Finset (Fin (2*d))) (b : Fin t → Fin (2*d)) (a : Fin t ⊕ Fin q)
    (heven : ∀ i, Even (F i)) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let D (k l : ℤ) (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL k l (M+1))
          (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e s
    let P k l := (τ.withDensity (D k l) (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      ((((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L a
        (P ((h : ℤ)-1) h - P h h)).variation)) ≤
      if 2 ≤ F 0-t then
        (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K 0).variation) *
          ENNReal.ofReal ((Real.sqrt (1000 * (2 : ℝ)^h))^(F 0-t))
      else 0 := by
  classical
  intro E τ D keep P
  have hsub :=
    nativeUVC3PlacedPushforward_sub_emptyBand L hL (M+1) ((h : ℤ)-1) h β κ E heven u τ keep
  dsimp only at hsub
  by_cases hall : ∀ i j, (κ i j).isSome
  · have hz : P ((h : ℤ)-1) h - P h h = 0 := by simpa only [ite_eq_left hall] using hsub
    simp only [hz, map_zero, smul_zero, VectorMeasure.variation_zero, lintegral_zero_measure, zero_le]
  have hs : P ((h : ℤ)-1) h - P h h = P ((h : ℤ)-1) h := by
    simpa only [ite_eq_right hall] using hsub
  rw [hs]
  let role := referenceUV_torusPlacedRole β κ
  by_cases hc : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  swap
  · have hD : D ((h : ℤ)-1) h = 0 := by
      funext x
      rw [Pi.zero_apply]
      unfold D
      rw [nativeUVC3PlacedCumulant_eq_zero_of_unbalanced L hL (M+1)
        (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1)) β κ E x hc, map_zero]
    simp [P, hD, VectorMeasure.withDensity_zero]
  have hslots : (referenceUV_placedSlots κ 0).card = t := by
    have he := Fintype.card_congr e
    simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
  have hcapacity := referenceUV_torusPlaced_sum_capacity β κ hc
  rw [Fin.sum_univ_one, hslots] at hcapacity
  have hproper : t < F 0 := by
    push Not at hall
    obtain ⟨i,j,hj⟩ := hall
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hne : referenceUV_placedSlots κ 0 ≠ Finset.univ := by
      intro hne
      have hj' : j ∈ referenceUV_placedSlots κ 0 := hne.symm ▸ Finset.mem_univ j
      exact hj (Finset.mem_filter.mp hj').2
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, hne⟩)
    simpa only [hslots, Finset.card_univ, Fintype.card_fin] using hlt
  have htwo : 2 ≤ F 0-t := by omega
  rw [ite_eq_left htwo]
  let G := 1000 * (2 : ℝ)^h
  have hp : (Real.sqrt G)^(F 0-t) = G^(firstTreeRoleCount role .fastBlack) := by
    rw [hcapacity, pow_mul, Real.sq_sqrt (by dsimp [G]; positivity)]
  change _ ≤ _ * ENNReal.ofReal ((Real.sqrt G)^(F 0-t))
  rw [hp]
  have : Nonempty (Fin t ⊕ Fin q) := ⟨a⟩
  have ht := nativeUVC3ShellMixedPlacement_pinnedVariation_le (s := 0)
    L hL hL₁ M h hM Q F K β κ e s u b a heven hc δ hδ η hη
  dsimp only at ht
  simp only [pow_zero, mul_one, Nat.sub_zero] at ht
  let W (i : Fin 1) := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation
  have hprod : (∏ i, W i) = W 0 := Fin.prod_univ_one W
  change _ ≤ ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList _ _,
    (∏ i, W i) * ENNReal.ofReal (G^(firstTreeRoleCount role .fastBlack)) at ht
  rw [hprod] at ht
  exact ht.trans (oneVertex_tree_sum_le _ _ zero_le)

/-- No nonlinear occupied family enters the empty-shell carry. This uses
the signed zero-covariance cumulant before taking any absolute values. -/
theorem nativeUVC3TopShellBlock_emptyBand_eq_zero_of_many
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : 2 ≤ S.card)
    (layout : ReferenceUVIncomingBlockEnumeration S) (χ : Fin q → Bool)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopShellBlockContraction L hL top M (M+1) h h v S layout χ u α = 0 := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun l => u.orderEmbOfFin rfl l
  have hb : 2 ≤ b := by simpa only [b, Fintype.card_coe] using hS
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hcov : nativeUVC3BandCovariance L hL h h (M+1) =
      referenceUV_bandCovariance L hL h h (M+1) :=
    (bandCovariance_self L hL h (M+1)).trans (referenceUV_bandCovariance_self L hL h (M+1)).symm
  unfold nativeUVC3TopShellBlockContraction
  dsimp only
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · rw [dite_eq_right hocc]
  rw [dite_eq_left hocc]
  refine smul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun κ _ => ?_
  by_cases hk : referenceUV_hasUniquePlacementLabels κ
  swap
  · rw [dite_eq_right hk]
  rw [dite_eq_left hk]
  by_cases hα : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
      (referenceUV_placedSlotEquiv κ hk l).2.val
  swap
  · rw [ite_eq_right hα]
  rw [ite_eq_left hα, hcov]
  have hz : (fun x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h h (M+1))
          (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))) = 0 := by
    funext x
    exact referenceUV_torusPlacedCumulant_coord_emptyBand_eq_zero_of_many hb L hL (M+1) h
      β κ E (fun i => (hocc i).2) x u
  simp only [E, Function.comp_def] at hz
  rw [hz, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

end TiltedIsing.Impl.Reference
