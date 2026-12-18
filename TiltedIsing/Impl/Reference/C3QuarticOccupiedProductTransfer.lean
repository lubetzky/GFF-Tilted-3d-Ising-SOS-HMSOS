-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedMomentTransfer
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # First-moment testing of the incoming occupied coefficient products -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The period can be real when forming the product of the incoming
coefficient measures. The existing sequential product limit then applies
along every sequence tending to the filter. -/
theorem packet7C3_coefficientProduct_variation_tendsto
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (V : J → ∀ i, VectorMeasure (X i) ℂ) [hFinite : ∀ j i, IsFiniteMeasure (V j i).variation]
    (W : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (W i).variation]
    (h : ∀ i, Tendsto (fun j => (V j i - W i).variation univ) l (𝓝 0)) :
    Tendsto (fun j => (referenceUV_coefficientProduct (V j) -
      referenceUV_coefficientProduct W).variation univ) l (𝓝 0) := by
  apply Filter.tendsto_of_seq_tendsto
  intro s hs
  letI seqFinite (k : ℕ) (i : Fin n) : IsFiniteMeasure ((V ∘ s) k i).variation := hFinite (s k) i
  exact referencePlanar_coefficientProduct_variation_tendsto (V ∘ s) W (fun i => (h i).comp hs)

private theorem incoming_sum_square_le_product (n : ℕ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (1 + ∑ i, w i)^2 ≤ ((n : ℝ) + 1)^2 * ∏ i, (1 + (w i)^2) := by
  let P := ∏ i, (1 + (w i)^2)
  have hP : 1 ≤ P := Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (sq_nonneg (w i))
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hEach (i : Fin n) : w i ≤ Real.sqrt P := by
    have hi : 1 + (w i)^2 ≤ P := by
      calc
        _ ≤ ∏ k : Fin n, max (1 + (w k)^2) 1 :=
          Finset.le_prod_max_one (Finset.mem_univ i) (fun k => 1 + (w k)^2)
        _ = P := Finset.prod_congr rfl fun k _ => max_eq_left (le_add_of_nonneg_right (sq_nonneg (w k)))
    apply (sq_le_sq₀ (hw i) (Real.sqrt_nonneg P)).mp
    rw [Real.sq_sqrt hP₀]
    exact (le_add_of_nonneg_left zero_le_one).trans hi
  have hOne : 1 ≤ Real.sqrt P := by
    simpa using Real.sqrt_le_sqrt hP
  have hSum : ∑ i, w i ≤ (n : ℝ) * Real.sqrt P := by
    calc
      _ ≤ ∑ _ : Fin n, Real.sqrt P := Finset.sum_le_sum fun i _ => hEach i
      _ = _ := by simp
  have h : 1 + ∑ i, w i ≤ ((n : ℝ) + 1) * Real.sqrt P := by
    rw [add_mul, one_mul, add_comm 1]
    exact add_le_add hSum hOne
  calc
    _ ≤ (((n : ℝ) + 1) * Real.sqrt P)^2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hw i)) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hP₀]

/-- Squared incoming position weights can be integrated before passing
to any retained displacement. The product of the input second moments
controls every selected fixed-arity product. -/
theorem packet7C3_coefficientProduct_positionMoment_le
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (V : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (V i).variation]
    (w : ∀ i, X i → ℝ) (hp : ∀ i x, 0 ≤ w i x)
    (hI : ∀ i, Integrable (fun x => 1 + (w i x)^2) (V i).variation) :
    let W (x : ∀ i, X i) := 1 + ∑ i, w i (x i)
    (∫⁻ x, ENNReal.ofReal (W x)^2 ∂(referenceUV_coefficientProduct V).variation) ≤
      ENNReal.ofReal (((n : ℝ)+1)^2 * ∏ i, ∫ x, (1 + (w i x)^2) ∂(V i).variation) := by
  intro W
  let μ := Measure.pi (fun i => (V i).variation)
  let P (x : ∀ i, X i) : ℝ := ∏ i, (1 + (w i (x i))^2)
  let C : ℝ := ((n : ℝ)+1)^2
  have hP : Integrable P μ := by
    unfold P μ
    exact Integrable.fintype_prod_dep (f := fun i x => 1 + (w i x)^2) hI
  have hPP (x : ∀ i, X i) : 0 ≤ C * P x := by
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => by positivity)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (W x)^2 ∂μ :=
      lintegral_mono' (referenceUV_coefficientProduct_variation_le V) le_rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal (C * P x) ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (1 + ∑ i, w i (x i))^2 ≤ ENNReal.ofReal (C * P x)
      rw [← ENNReal.ofReal_pow (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hp i (x i)))]
      exact ENNReal.ofReal_le_ofReal (incoming_sum_square_le_product n (fun i => w i (x i))
        (fun i => hp i (x i)))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hP.const_mul C) (ae_of_all _ hPP), integral_const_mul]
      unfold μ P
      rw [integral_fintype_prod_eq_prod (fun i x => 1 + (w i x)^2)]

/-- Second moments of the individual incoming coefficients allow the
actual varying product to test a pointwise-convergent signed row with
one incoming position moment. The period is taken only after the
joining of the input coefficient measures. -/
theorem packet7C3_occupiedProduct_pair_tendsto_of_positionMoments
    {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (V : J → ∀ i, VectorMeasure (X i) ℂ) [∀ j i, IsFiniteMeasure (V j i).variation]
    (P : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (P i).variation]
    (hV : ∀ i, Tendsto (fun j => (V j i - P i).variation univ) l (𝓝 0))
    (w : ∀ i, X i → ℝ) (hw : ∀ i, Measurable (w i)) (hp : ∀ i x, 0 ≤ w i x)
    (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hPV : ∀ i, Integrable (fun x => 1 + (w i x)^2) (P i).variation)
    (hMoment : ∀ᶠ j in l, ∀ i, Integrable (fun x => 1 + (w i x)^2) (V j i).variation ∧
      (∫ x, (1+(w i x)^2) ∂(V j i).variation) ≤ B i)
    (F : J → (∀ i, X i) → ℂ) (G : (∀ i, X i) → ℂ)
    (A : ℝ) (hA : 0 ≤ A) (hF : ∀ᶠ j in l, Measurable (F j))
    (hBound : ∀ᶠ j in l, ∀ x, ‖F j x‖ ≤ A * (1 + ∑ i, w i (x i)))
    (hLimit : ∀ x, Tendsto (fun j => F j x) l (𝓝 (G x))) :
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun j => ∫ᵛ x, F j x ∂[mul; referenceUV_coefficientProduct (V j)]) l
      (𝓝 (∫ᵛ x, G x ∂[mul; referenceUV_coefficientProduct P])) := by
  intro mul
  let ν (j : J) := referenceUV_coefficientProduct (V j)
  let μ := referenceUV_coefficientProduct P
  let W (x : ∀ i, X i) := 1 + ∑ i, w i (x i)
  let a (x : ∀ i, X i) := A * W x
  let D (m : Measure (∀ i, X i)) := ∫⁻ x, ENNReal.ofReal (W x)^2 ∂m
  let C (b : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ)+1)^2 * ∏ i, b i)
  let Cμ := C (fun i => ∫ x, (1 + (w i x)^2) ∂(P i).variation)
  have hMeas : Measurable W := measurable_const.add
    (Finset.measurable_sum _ fun i _ => (hw i).comp (measurable_pi_apply i))
  have hW (x : ∀ i, X i) : 1 ≤ W x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp i (x i))
  have hDμ : D μ.variation ≤ Cμ := packet7C3_coefficientProduct_positionMoment_le P w hp hPV
  have hDν : ∀ᶠ j in l, D (ν j).variation ≤ C B := by
    filter_upwards [hMoment] with j hj
    refine (packet7C3_coefficientProduct_positionMoment_le (V j) w hp (fun i => (hj i).1)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hNonneg (i : Fin n) : 0 ≤ ∫ x, (1 + (w i x)^2) ∂(V j i).variation :=
      integral_nonneg fun _ => by positivity
    exact Finset.prod_le_prod₀ (fun i _ => hNonneg i) (fun i _ => (hj i).2)
  have hInt (m : Measure (∀ i, X i)) (hm : D m ≠ ⊤) : Integrable a m := by
    have hIW : Integrable W m := by
      refine ⟨hMeas.aestronglyMeasurable, ?_⟩
      apply lt_of_le_of_lt _ hm.lt_top
      apply lintegral_mono
      intro x
      change ‖W x‖ₑ ≤ ENNReal.ofReal (W x)^2
      rw [← ofReal_norm, Real.norm_of_nonneg (zero_le_one.trans (hW x)),
        ← ENNReal.ofReal_pow (zero_le_one.trans (hW x))]
      apply ENNReal.ofReal_le_ofReal
      exact le_self_pow₀ (hW x) (by decide)
    exact hIW.const_mul A
  have hDsub : ∀ᶠ j in l, (∫⁻ x, ENNReal.ofReal (a x)^2 ∂(ν j - μ).variation) ≤
      ENNReal.ofReal A^2 * (C B + Cμ) := by
    filter_upwards [hDν] with j hj
    have hBound : D (ν j - μ).variation ≤ C B + Cμ := by
      refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
      rw [lintegral_add_measure]
      exact add_le_add hj hDμ
    simp only [a, ENNReal.ofReal_mul hA, mul_pow]
    have hm : Measurable (fun x => ENNReal.ofReal (W x)^2) :=
      (ENNReal.measurable_ofReal.comp hMeas).pow_const 2
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl hBound
  have hC : ENNReal.ofReal A^2 * (C B + Cμ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  have hTV := packet7C3_coefficientProduct_variation_tendsto V P hV
  exact packet7C3_occupiedPairing_tendsto_of_weightedVariation ν μ F G a
    (hInt _ (ne_of_lt (hDμ.trans_lt ENNReal.ofReal_lt_top)))
    (hDν.mono fun _ hj => hInt _ (ne_of_lt (hj.trans_lt ENNReal.ofReal_lt_top)))
    hF hBound hLimit (packet7C3_weightedVariation_tendsto_of_secondMoment _ a
      (hMeas.const_mul A) (fun x => mul_nonneg hA (zero_le_one.trans (hW x))) _ hC hTV hDsub)

end TiltedIsing.Impl.Reference
