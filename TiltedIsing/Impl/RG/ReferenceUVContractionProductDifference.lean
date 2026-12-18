-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import Mathlib.Tactic

/-! # Telescoping the actual product of incoming coefficient measures -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem complexMeasure_prod_add_left
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ μ₂ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ₁.variation] [IsFiniteMeasure μ₂.variation] [IsFiniteMeasure ν.variation] :
    (μ₁+μ₂).prod ν (ContinuousLinearMap.mul ℝ ℂ) =
      μ₁.prod ν (ContinuousLinearMap.mul ℝ ℂ) + μ₂.prod ν (ContinuousLinearMap.mul ℝ ℂ) := by
  have : IsFiniteMeasure (μ₁+μ₂).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A B hA hB
  simp only [add_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', add_mul]

private theorem complexMeasure_prod_add_right
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (ν₁ ν₂ : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν₁.variation] [IsFiniteMeasure ν₂.variation] :
    μ.prod (ν₁+ν₂) (ContinuousLinearMap.mul ℝ ℂ) =
      μ.prod ν₁ (ContinuousLinearMap.mul ℝ ℂ) + μ.prod ν₂ (ContinuousLinearMap.mul ℝ ℂ) := by
  have : IsFiniteMeasure (ν₁+ν₂).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A B hA hB
  simp only [add_apply, VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply', mul_add]

/-- Independent coefficient products are additive in each specified
incoming coordinate, with the other coordinates unchanged. -/
theorem referenceUV_coefficientProduct_add_of_eq_off
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν τ : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    [∀ i, IsFiniteMeasure (τ i).variation]
    (i : Fin n) (hi : μ i = ν i + τ i)
    (he : ∀ j, j ≠ i → μ j = ν j ∧ μ j = τ j) :
    referenceUV_coefficientProduct μ =
      referenceUV_coefficientProduct ν + referenceUV_coefficientProduct τ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let σ := (0 : Fin (n+1)).succAbove
    let p (W : ∀ i, VectorMeasure (X i) ℂ) := referenceUV_coefficientProduct (fun j => W (σ j))
    have hfinν : IsFiniteMeasure (p ν).variation := referenceUV_coefficientProduct_finite _
    have hfinτ : IsFiniteMeasure (p τ).variation := referenceUV_coefficientProduct_finite _
    let e := (MeasurableEquiv.piFinSuccAbove X (0 : Fin (n+1))).symm
    have hmap (U V : VectorMeasure (X 0 × (∀ j, X (σ j))) ℂ) :
        (U+V).map e = U.map e + V.map e := by
      simp only [← VectorMeasure.mapGm_apply, map_add]
    change (((μ 0).prod (p μ) (ContinuousLinearMap.mul ℝ ℂ)).map e) =
      (((ν 0).prod (p ν) (ContinuousLinearMap.mul ℝ ℂ)).map e) +
      (((τ 0).prod (p τ) (ContinuousLinearMap.mul ℝ ℂ)).map e)
    cases i using Fin.cases with
    | zero =>
      have hν : p μ = p ν := by
        unfold p
        congr 1
        funext j
        exact (he (σ j) (Fin.succAbove_ne _ _)).1
      have hτ : p μ = p τ := by
        unfold p
        congr 1
        funext j
        exact (he (σ j) (Fin.succAbove_ne _ _)).2
      have hfinμ : IsFiniteMeasure (p μ).variation := referenceUV_coefficientProduct_finite _
      rw [hi, complexMeasure_prod_add_left, hmap]
      have hleft := congrArg (fun V => ((ν 0).prod V (ContinuousLinearMap.mul ℝ ℂ)).map e) hν
      have hright := congrArg (fun V => ((τ 0).prod V (ContinuousLinearMap.mul ℝ ℂ)).map e) hτ
      exact congrArg₂ (· + ·) hleft hright
    | succ i =>
      have h0 := he 0 (Fin.succ_ne_zero i).symm
      have htail : p μ = p ν + p τ := ih
        (fun j => μ (σ j)) (fun j => ν (σ j)) (fun j => τ (σ j))
        i hi (fun j hj => he (σ j) (fun hh => hj ((Fin.succAbove_right_injective (p := (0 : Fin (n+1)))) hh)))
      rw [htail, complexMeasure_prod_add_right, hmap, ← h0.1, ← h0.2]

/-- The finite difference of two products of incoming measures is
the sum of products with one differenced factor. Earlier coordinates
take the first family and later coordinates take the second. -/
theorem referenceUV_coefficientProduct_sub_eq_sum
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation] :
    referenceUV_coefficientProduct μ - referenceUV_coefficientProduct ν =
      ∑ i : Fin n, referenceUV_coefficientProduct (fun j =>
        if j = i then μ j - ν j else if j < i then μ j else ν j) := by
  classical
  let W (k : ℕ) (j : Fin n) := if j.val < k then μ j else ν j
  let D (i j : Fin n) := if j = i then μ j - ν j else W i.val j
  haveI hW (k : ℕ) (j : Fin n) : IsFiniteMeasure (W k j).variation := by
    unfold W
    split <;> infer_instance
  haveI hD (i j : Fin n) : IsFiniteMeasure (D i j).variation := by
    unfold D
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · infer_instance
  let P (k : ℕ) := referenceUV_coefficientProduct (W k)
  have hs (i : Fin n) : P (i.val+1) - P i.val = referenceUV_coefficientProduct (D i) := by
    have hi : W (i.val+1) i = W i.val i + D i i := by simp [W, D]
    have he (j : Fin n) (hj : j ≠ i) : W (i.val+1) j = W i.val j ∧ W (i.val+1) j = D i j := by
      have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have h : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [W, D, hj, h]
    unfold P
    rw [referenceUV_coefficientProduct_add_of_eq_off _ _ _ i hi he]
    abel
  have hzero : W 0 = ν := by funext i; simp [W]
  have hlast : W n = μ := by funext i; simp [W, i.isLt]
  have hsum : (∑ i : Fin n, (P (i.val+1) - P i.val)) = P n - P 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => P (k+1)-P k)]
    exact Finset.sum_range_sub P n
  change referenceUV_coefficientProduct μ - referenceUV_coefficientProduct ν = ∑ i : Fin n, referenceUV_coefficientProduct (D i)
  calc
    _ = P n - P 0 := by unfold P; rw [hlast, hzero]
    _ = _ := hsum.symm.trans (Finset.sum_congr rfl (fun i _ => hs i))

open scoped MeasureTheory

/-- The spatial pushforward of the contraction difference telescopes
over its incoming blocks, with the same density and output chart
used in every term. -/
theorem referenceUV_weightedContraction_sub_eq_sum
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y : Type*} [MeasurableSpace Y]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (D : (∀ i, X i) → ℂ) (keep : (∀ i, X i) → Y)
    (hμ : (referenceUV_coefficientProduct μ).Integrable D)
    (hν : (referenceUV_coefficientProduct ν).Integrable D) :
    let W (i j : Fin n) := if j = i then μ j - ν j else if j < i then μ j else ν j
    let P (κ : ∀ i, VectorMeasure (X i) ℂ) :=
      ((referenceUV_coefficientProduct κ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∀ i, (referenceUV_coefficientProduct (W i)).Integrable D) →
    P μ - P ν = ∑ i : Fin n, P (W i) := by
  classical
  intro W P hI
  let B := ContinuousLinearMap.mul ℝ ℂ
  let M (a : ∀ i, VectorMeasure (X i) ℂ) := referenceUV_coefficientProduct a
  let V (ρ : VectorMeasure (∀ i, X i) ℂ) := ρ.withDensity D B
  have hV : V (M μ) - V (M ν) = ∑ i : Fin n, V (M (W i)) := by
    apply VectorMeasure.ext
    intro T hT
    let R : VectorMeasure (∀ i, X i) ℂ →+ VectorMeasure (∀ i, X i) ℂ :=
      { toFun := fun ρ => ρ.restrict T
        map_zero' := VectorMeasure.restrict_zero
        map_add' := fun ρ σ => VectorMeasure.restrict_add ρ σ T }
    let E : VectorMeasure (∀ i, X i) ℂ →+ ℂ :=
      { toFun := fun ρ => ρ T
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change E (V (M μ) - V (M ν)) = E (∑ i : Fin n, V (M (W i)))
    rw [map_sub, map_sum]
    change V (M μ) T - V (M ν) T = ∑ i : Fin n, V (M (W i)) T
    unfold V
    rw [VectorMeasure.withDensity_apply hμ, VectorMeasure.withDensity_apply hν,
      ← VectorMeasure.integral_sub_vectorMeasure hμ.restrict hν.restrict]
    have ht : (M μ).restrict T - (M ν).restrict T = ∑ i : Fin n, (M (W i)).restrict T := by
      change R (M μ) - R (M ν) = ∑ i : Fin n, R (M (W i))
      rw [← map_sub, ← map_sum]
      exact congrArg R (referenceUV_coefficientProduct_sub_eq_sum μ ν)
    rw [ht, VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => (hI i).restrict)]
    exact Finset.sum_congr rfl fun i _ => (VectorMeasure.withDensity_apply (hI i)).symm
  change (VectorMeasure.mapGm keep) (V (M μ)) - (VectorMeasure.mapGm keep) (V (M ν)) =
    ∑ i : Fin n, (VectorMeasure.mapGm keep) (V (M (W i)))
  rw [← map_sub, ← map_sum, hV]

end TiltedIsing.Impl.RG
