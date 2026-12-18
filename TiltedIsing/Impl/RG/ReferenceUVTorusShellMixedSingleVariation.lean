-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarry
public import TiltedIsing.Impl.RG.ReferenceUVShellDimension
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementCount
import Mathlib.Tactic

/-! # Single-block shell increments of arbitrary finite pinned measures -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem oneVertex_tree_sum_le
    {m : ℕ} (b w : Fin m → Fin 1) {c : ℝ≥0∞} (hc : 0 ≤ c) :
    (∑ S ∈ wickSpanningTrees (V := Fin 1),
      ∑ _ ∈ compatibleContractionHistories S.toList b w, c) ≤ c := by
  classical
  calc
    _ ≤ ∑ S ∈ ({∅} : Finset (Finset (ForestPair (Fin 1)))),
        ∑ _ ∈ compatibleContractionHistories S.toList b w, c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        have h := wickSpanningTrees_card hS
        have h0 : S.card = 0 := by simpa using h
        simpa only [Finset.mem_singleton] using Finset.card_eq_zero.mp h0
      · intro S _ _
        exact Finset.sum_nonneg fun _ _ => hc
    _ ≤ c := by
      simp only [Finset.sum_singleton]
      rw [show (∅ : Finset (ForestPair (Fin 1))).toList = [] from Finset.toList_eq_nil.mpr rfl]
      let A := compatibleContractionHistories ([] : List (ForestPair (Fin 1))) b w
      change (∑ _ ∈ A, c) ≤ c
      letI : Subsingleton (ContractionHistory m 0) := inferInstanceAs (Subsingleton Unit)
      have hA : A ⊆ ({Unit.unit} : Finset (ContractionHistory m 0)) := by
        intro x _
        exact Finset.mem_singleton.mpr (Subsingleton.elim x Unit.unit)
      calc
        _ ≤ ∑ _ ∈ ({Unit.unit} : Finset (ContractionHistory m 0)), c :=
          Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => hc
        _ = _ := Finset.sum_singleton _ _

/-- The Gram estimate for a single incoming block uses one determinant
of order equal to the number of integrated pairs. -/
theorem referenceUV_torusMixedSinglePlacement_steinerVariation_le
    {d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M)
    (q' f' : Fin 1 → ℕ)
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let m := firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let μ := fun i => referenceUV_restoreCoefficient L (K i)
    let D := fun (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1) h M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
        (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K 0).variation) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^m) := by
  intro m E μ D keep ν
  have ht := referenceUV_torusMixedShellPlacement_steinerVariation_le (s := 0)
    L hL hL₁ M h hh hM q' f' K β κ e t u b a heven hc δ hδ η hη
  dsimp only at ht
  simp only [Nat.zero_add, Fin.prod_univ_one, pow_zero, mul_one, Nat.sub_zero] at ht
  refine ht.trans ((oneVertex_tree_sum_le _ _ zero_le).trans_eq ?_)
  let W (i : Fin 1) := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
    (K i).variation
  have hprod : (∏ i : Fin 1, W i) = W 0 := Fin.prod_univ_one W
  change ((∏ i : Fin 1, W i) * (volume : Measure (ReferenceUVSquareTorus L)) Set.univ) *
    ENNReal.ofReal ((1000 * (2 : ℝ)^h)^m) = _
  rw [hprod]
  change W 0 * _ * _ = _ * W 0 * _
  ac_rfl

/-- After subtracting the empty shell, an unbalanced placement or
a placement that retains every occurrence contributes zero. Every
remaining placement pays the Gram constant once per integrated pair. -/
theorem referenceUV_torusMixedSinglePlacement_increment_le
    {d t q : ℕ} [Nonempty (Fin t ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M)
    (q' f' : Fin 1 → ℕ)
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (σ : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin t → Fin (2*d)) (a : Fin t ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let μ := fun i => referenceUV_restoreCoefficient L (K i)
    let D (k l : ℤ) (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL k l M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e σ
    let ν (k l : ℤ) := ((referenceUV_coefficientProduct μ).withDensity (D k l)
      (ContinuousLinearMap.mul ℝ ℂ)).map keep
    letI : Decidable (2 ≤ f' 0-t) := inferInstance
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      (referenceUV_wrappedCoefficientReanchor L a (ν (h-1) h-ν h h)).variation) ≤
      if 2 ≤ f' 0-t then
        (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
          (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K 0).variation) *
            ENNReal.ofReal ((Real.sqrt (1000 * (2 : ℝ)^h))^(f' 0-t))
      else 0 := by
  classical
  intro E μ D keep ν
  have hstep : h-1 + (↑(1 : ℕ) : ℤ) = h := by omega
  have hsub := referenceUV_torusPlacedPushforward_sub_emptyBand L hL M (h-1) h 1
    β κ E heven u (referenceUV_coefficientProduct μ) keep
  dsimp only at hsub
  rw [hstep] at hsub
  by_cases hall : ∀ i j, (κ i j).isSome
  · have hs : ν (h-1) h-ν h h = 0 := by rw [ite_eq_left hall] at hsub; exact hsub
    simp only [hs, map_zero, VectorMeasure.variation_zero, lintegral_zero_measure, zero_le]
  · have hs : ν (h-1) h-ν h h = ν (h-1) h := by rw [ite_eq_right hall] at hsub; exact hsub
    rw [hs]
    let role := referenceUV_torusPlacedRole β κ
    by_cases hc : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · have ht := referenceUV_torusMixedSinglePlacement_steinerVariation_le L hL hL₁ M h hh hM
        q' f' K β κ e σ u b a heven hc δ hδ η hη
      have hslots : (referenceUV_placedSlots κ 0).card = t := by
        have he := Fintype.card_congr e
        simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe, Fin.sum_univ_one] using he.symm
      have hcapacity := referenceUV_torusPlaced_sum_capacity β κ hc
      rw [Fin.sum_univ_one, hslots] at hcapacity
      have hproper : t < f' 0 := by
        push Not at hall
        obtain ⟨i,j,hj⟩ := hall
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        have hne : referenceUV_placedSlots κ 0 ≠ Finset.univ := by
          intro hne
          have hj' : j ∈ referenceUV_placedSlots κ 0 := hne.symm ▸ Finset.mem_univ j
          exact hj (Finset.mem_filter.mp hj').2
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _,hne⟩)
        simpa only [hslots, Finset.card_univ, Fintype.card_fin] using hlt
      have htwo : 2 ≤ f' 0-t := by omega
      rw [ite_eq_left htwo]
      have hp : (Real.sqrt (1000 * (2 : ℝ)^h))^(f' 0-t) =
          (1000 * (2 : ℝ)^h)^(firstTreeRoleCount role .fastBlack) := by
        rw [hcapacity, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hp]
      exact ht
    · have hd : D (h-1) h = 0 := by
        funext x
        have hz := referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced L hL M (h-1) 1 β κ E x hc
        rw [hstep] at hz
        unfold D
        simp only [hz, map_zero, Pi.zero_apply]
      simp [ν, hd, VectorMeasure.withDensity_zero]

/-- The difference of two single-block increments is bounded by the
weighted variation of the difference of the incoming measures. -/
theorem referenceUV_torusSinglePlacement_cutoffDifference_le
    {d t q : ℕ} [Nonempty (Fin t ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M)
    (q' f' : Fin 1 → ℕ)
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (σ : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin t → Fin (2*d)) (a : Fin t ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let D (k l : ℤ) (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL k l M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e σ
    let ν (X : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) (k l : ℤ) :=
      ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (X i))).withDensity (D k l)
      (ContinuousLinearMap.mul ℝ ℂ)).map keep
    letI : Decidable (2 ≤ f' 0-t) := inferInstance
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
      (referenceUV_wrappedCoefficientReanchor L a ((ν K (h-1) h-ν K h h)-(ν J (h-1) h-ν J h h))).variation) ≤
      if 2 ≤ f' 0-t then
        (volume : Measure (ReferenceUVSquareTorus L)) Set.univ *
          (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K 0-J 0).variation) *
            ENNReal.ofReal ((Real.sqrt (1000 * (2 : ℝ)^h))^(f' 0-t))
      else 0  := by
  classical
  intro E D keep ν
  let U (i : Fin 1) := K i-J i
  haveI (i : Fin 1) : IsFiniteMeasure (U i).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hν (k l : ℤ) : ν K k l - ν J k l = ν U k l := by
    have hD : Continuous (D k l) :=
      referenceUV_torusPlacedCumulant_continuous L hL M k l β κ E ((monomialBasis d).coord u)
    have H := referenceUV_torusRestoreWeightedPushforward_sub_eq_sum L K J (D k l) hD keep
    dsimp only at H
    rw [Fin.sum_univ_one] at H
    have hU (j : Fin 1) : (if j = 0 then K j - J j else if j < 0 then K j else J j) = U j := by
      rw [ite_eq_left (Subsingleton.elim j 0)]
    simp only [hU] at H
    exact H
  rw [sub_sub_sub_comm, hν, hν]
  exact referenceUV_torusMixedSinglePlacement_increment_le L hL hL₁ M h hh hM
    q' f' U β κ e σ u b a heven δ hδ η hη

end TiltedIsing.Impl.RG
