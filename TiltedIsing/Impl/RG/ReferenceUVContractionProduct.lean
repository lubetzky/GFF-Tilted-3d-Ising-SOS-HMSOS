-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Pairings of independent coefficient vertices

At any fixed number of vertices, a product of one test
per incoming coefficient pairs as the product of the vertex
pairings. A finite sum of such tests can be integrated termwise.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Product of the incoming complex vector measures. The recursion
uses distinct coordinates even when some measures charge diagonals. -/
@[expose] noncomputable def referenceUV_coefficientProduct :
    {n : ℕ} → {X : Fin n → Type*} → [∀ i, MeasurableSpace (X i)] →
      (∀ i, VectorMeasure (X i) ℂ) → VectorMeasure (∀ i, X i) ℂ
  | 0, _, _, _ => VectorMeasure.dirac (fun i => Fin.elim0 i) 1
  | n+1, X, _, μ =>
    ((μ 0).prod (referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i)))
      (ContinuousLinearMap.mul ℝ ℂ)).map (MeasurableEquiv.piFinSuccAbove X 0).symm

/-- Finite variation is preserved by taking the coefficient product. -/
theorem referenceUV_coefficientProduct_finite {n : ℕ}
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [hfin : ∀ i, IsFiniteMeasure (μ i).variation] :
    IsFiniteMeasure (referenceUV_coefficientProduct μ).variation := by
  induction n with
  | zero => unfold referenceUV_coefficientProduct; infer_instance
  | succ n ih =>
    unfold referenceUV_coefficientProduct
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i))
    have : IsFiniteMeasure ρ.variation := ih _
    let B := ContinuousLinearMap.mul ℝ ℂ
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have : IsFiniteMeasure (μ 0).variation := hfin 0
    have : IsFiniteMeasure ((μ 0).prod ρ B).variation := inferInstance
    change IsFiniteMeasure (((μ 0).prod ρ B).map e.symm).variation
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

private theorem prod_split {n : ℕ} {X : Fin (n+1) → Type*} [∀ i, MeasurableSpace (X i)]
    (a : ∀ i, X i → ℂ) (p : X 0 × (∀ i : Fin n, X ((0 : Fin (n+1)).succAbove i))) :
    (∏ i, a i ((MeasurableEquiv.piFinSuccAbove X 0).symm p i)) =
      a 0 p.1 * ∏ i : Fin n, a ((0 : Fin (n+1)).succAbove i) (p.2 i) := by
  let e := MeasurableEquiv.piFinSuccAbove X 0
  have h := e.apply_symm_apply p
  have h₀ : e.symm p 0 = p.1 := congrArg Prod.fst h
  have hs (i : Fin n) : e.symm p ((0 : Fin (n+1)).succAbove i) = p.2 i := congrFun (congrArg Prod.snd h) i
  change (∏ i, a i (e.symm p i)) = _
  rw [Fin.prod_univ_succAbove _ 0, h₀]
  simp_rw [hs]

/-- An integrable test on each vertex gives an integrable separated
test on the entire contracted configuration before slot projection. -/
theorem referenceUV_coefficientProduct_integrable {n : ℕ}
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (a : ∀ i, X i → ℂ) (ha : ∀ i, (μ i).Integrable (a i)) :
    (referenceUV_coefficientProduct μ).Integrable (fun x => ∏ i, a i (x i)) := by
  induction n with
  | zero =>
    have := referenceUV_coefficientProduct_finite μ
    simp
  | succ n ih =>
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i))
    have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite _
    let e := MeasurableEquiv.piFinSuccAbove X 0
    let B := ContinuousLinearMap.mul ℝ ℂ
    let f := fun x : ∀ i, X i => ∏ i, a i (x i)
    have h₀ : ρ.Integrable (fun y => ∏ i : Fin n, a ((0 : Fin (n+1)).succAbove i) (y i)) :=
      ih (fun i => μ ((0 : Fin (n+1)).succAbove i)) _ (fun i => ha ((0 : Fin (n+1)).succAbove i))
    have h := ((ha 0).mul_prod h₀).prod_vectorMeasure (B := B)
    have he (p : X 0 × (∀ i : Fin n, X ((0 : Fin (n+1)).succAbove i))) :
        f (e.symm p) = a 0 p.1 * ∏ i : Fin n, a ((0 : Fin (n+1)).succAbove i) (p.2 i) := by
      exact prod_split a p
    change (((μ 0).prod ρ B).map e.symm).Integrable f
    apply e.symm.measurableEmbedding.integrable_map_vectorMeasure.mpr
    rw [show f ∘ e.symm = fun p => a 0 p.1 * ∏ i : Fin n,
      a ((0 : Fin (n+1)).succAbove i) (p.2 i) from funext he]
    exact h

/-- The paired product of the coefficient measures is multiplicative
on one test per vertex, for any finite number of vertices. -/
theorem referenceUV_coefficientProduct_pair {n : ℕ}
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (a : ∀ i, X i → ℂ) (ha : ∀ i, (μ i).Integrable (a i)) :
    (∫ᵛ x, (∏ i, a i (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct μ]) =
        ∏ i, ∫ᵛ y, a i y ∂[ContinuousLinearMap.mul ℝ ℂ; μ i] := by
  induction n with
  | zero =>
    unfold referenceUV_coefficientProduct
    simp [VectorMeasure.integral_dirac' stronglyMeasurable_const]
  | succ n ih =>
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i))
    have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite _
    let e := MeasurableEquiv.piFinSuccAbove X 0
    let B := ContinuousLinearMap.mul ℝ ℂ
    let f := fun x : ∀ i, X i => ∏ i, a i (x i)
    change (∫ᵛ x, f x ∂[B; ((μ 0).prod ρ B).map e.symm]) = _
    have hm : (∫ᵛ x, f x ∂[B; ((μ 0).prod ρ B).map e.symm]) =
        ∫ᵛ p, f (e.symm p) ∂[B; (μ 0).prod ρ B] :=
      VectorMeasure.integral_map_equiv e.symm f
    rw [hm, Fin.prod_univ_succAbove _ 0]
    have hsep (p : X 0 × (∀ i : Fin n, X ((0 : Fin (n+1)).succAbove i))) :
        f (e.symm p) = a 0 p.1 * ∏ i : Fin n,
          a ((0 : Fin (n+1)).succAbove i) (p.2 i) := prod_split a p
    simp_rw [hsep]
    have hρ : ρ.Integrable (fun y => ∏ i : Fin n, a ((0 : Fin (n+1)).succAbove i) (y i)) :=
      referenceUV_coefficientProduct_integrable _ _ (fun i => ha ((0 : Fin (n+1)).succAbove i))
    rw [referenceUV_pair_separated _ _ _ _ (ha 0) hρ]
    congr 1
    exact ih _ _ (fun i => ha ((0 : Fin (n+1)).succAbove i))

/-- Integration against independent coefficient measures commutes
with a multilinear contraction on finite-dimensional probe spaces.
The basis expansion is taken in the vertex probes. -/
theorem referenceUV_coefficientProduct_pair_multilinear {n : ℕ}
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    {J E : Type*} [Fintype J] [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis J ℂ E) (F : MultilinearMap ℂ (fun _ : Fin n => E) ℂ)
    (v : ∀ i, X i → E) (hv : ∀ i j, (μ i).Integrable (fun z => b.coord j (v i z))) :
    (∫ᵛ x, F (fun i => v i (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct μ]) =
      F (fun i => ∑ j, (∫ᵛ z, b.coord j (v i z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b j) := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := referenceUV_coefficientProduct μ
  let p (a : Fin n → J) (i : Fin n) (z : X i) := b.coord (a i) (v i z)
  let c (a : Fin n → J) := F (fun i => b (a i))
  have hExpand (w : Fin n → J → ℂ) : F (fun i => ∑ j, w i j • b j) =
      ∑ a : Fin n → J, c a * (∏ i, w i (a i)) := by
    simp only [F.map_sum, F.map_smul_univ, c, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hPoint (x : ∀ i, X i) : F (fun i => v i (x i)) =
      ∑ a : Fin n → J, c a * (∏ i, p a i (x i)) := by
    have hrepr (i : Fin n) :
        (∑ j, b.coord j (v i (x i)) • b j) = v i (x i) := b.sum_repr _
    rw [← funext hrepr]
    exact hExpand (fun i j => b.coord j (v i (x i)))
  have hI (a : Fin n → J) : τ.Integrable (fun x => ∏ i, p a i (x i)) :=
    referenceUV_coefficientProduct_integrable μ _ (fun i => hv i (a i))
  change (∫ᵛ x, F (fun i => v i (x i)) ∂[B; τ]) =
    F (fun i => ∑ j, (∫ᵛ z, b.coord j (v i z) ∂[B; μ i]) • b j)
  simp_rw [hPoint]
  rw [VectorMeasure.integral_finsetSum Finset.univ (fun a _ =>
    (hI a).const_mul (c a)), hExpand]
  apply Finset.sum_congr rfl
  intro a _
  rw [referenceUV_pair_const_mul τ _ (hI a), referenceUV_coefficientProduct_pair μ _
    (fun i => hv i (a i))]

end TiltedIsing.Impl.RG
