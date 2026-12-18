-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
public import TiltedIsing.Impl.RG.ReferencePlanarBlockReserve
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.Tactic

/-! # Integrating a finite-size history error against pinned incoming measures -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The difference of two integrated histories is bounded by the
product of the incoming weighted variations once the pointwise
finite-size error has a product majorant. The residual reserve
multiplies the difference before applying variation. -/
theorem referencePlanar_historyProduct_pair_sub_enorm_le_of_majorant
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (T P : (∀ i, X i) → ℂ)
    (w : ∀ i, X i → ℝ≥0∞) (hw : ∀ i, Measurable (w i)) (ρ C : ℝ≥0∞)
    (hρ : ρ ≠ ∞) :
    let ν := referenceUV_coefficientProduct μ
    let B := ContinuousLinearMap.mul ℝ ℂ
    ν.Integrable T → ν.Integrable P →
    (∀ᵐ x ∂ν.variation, ρ * ‖T x - P x‖ₑ ≤ C * ∏ i, w i (x i)) →
    ρ * ‖(∫ᵛ x, T x ∂[B; ν]) - ∫ᵛ x, P x ∂[B; ν]‖ₑ ≤
      C * ∏ i, ∫⁻ x, w i x ∂(μ i).variation := by
  intro ν B hT hP hcmp
  rw [← VectorMeasure.integral_fun_sub hT hP]
  have hB : ‖B‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hw' : Measurable (fun x : ∀ i, X i => ∏ i, w i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ => (hw i).comp (measurable_pi_apply i)
  calc
    _ ≤ ρ * ∫⁻ x, ‖T x - P x‖ₑ ∂ν.variation := by
      refine mul_le_mul' le_rfl (VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_)
      exact mul_le_of_le_one_left' hB
    _ = ∫⁻ x, ρ * ‖T x - P x‖ₑ ∂ν.variation := (lintegral_const_mul' _ _ hρ).symm
    _ ≤ ∫⁻ x, C * ∏ i, w i (x i) ∂ν.variation := lintegral_mono_ae hcmp
    _ ≤ ∫⁻ x, C * ∏ i, w i (x i) ∂Measure.pi (fun i => (μ i).variation) :=
      lintegral_mono' (referenceUV_coefficientProduct_variation_le μ) le_rfl
    _ = _ := by rw [lintegral_const_mul _ hw', lintegral_pi_mul _ _ hw]

open Grassmann in
/-- Each fermion word's winding charge fits in the corresponding
incoming Steiner weight at exponent `κ + c/2`. Source positions can
enlarge the incoming block diameter and remain in its norm. -/
theorem referencePlanar_placedHistory_blockReserve_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (f g : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (f i) ⊕ Fin (g i))]
    (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)) (owner_place : ∀ k, a.owner k = (pick k).1)
    (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
    (s κ c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let field (k : Fin (q+q+n)) := pos (pick k).1 (.inl (pick k).2)
    let B (i : Fin (r+1)) := √(s * Metric.diam (Set.range (fun j => field ((a.words i).get j))))
    let W (κ : ℝ) (i : Fin (r+1)) := referenceUV_steinerWeight κ (Finset.univ.image fun u => s • pos i u)
    Real.exp (c * ∑ i, B i) * (∏ i, W κ i) ≤ ∏ i, W (κ+c/2) i := by
  classical
  intro field B W
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => by dsimp only [W, referenceUV_steinerWeight]; positivity)
  intro i _
  let X := Finset.univ.image (pos i)
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  have hsub : Set.range (fun j => field ((a.words i).get j)) ⊆ (X : Set (ℝ × ℝ)) := by
    rintro _ ⟨j, rfl⟩
    let k := (a.words i).get j
    have hk : (pick k).1 = i := (owner_place k).symm.trans (a.support i k (List.get_mem _ _))
    let m : Fin (f i) := hk ▸ (pick k).2
    have hm : (⟨i, m⟩ : Σ u, Fin (f u)) = pick k := by
      apply Sigma.ext hk.symm
      change HEq (hk ▸ (pick k).2) (pick k).2
      exact eqRec_heq (φ := fun i => Fin (f i)) hk (pick k).2
    have he : field k = pos i (.inl m) := by
      unfold field
      rw [← hm]
    change field k ∈ (X : Set _)
    rw [he]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hdiam := Metric.diam_mono hsub X.finite_toSet.isBounded
  have hB : B i ≤ √(s * Metric.diam (X : Set (ℝ × ℝ))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs)
  calc
    Real.exp (c * B i) * W κ i ≤ Real.exp (c * √(s * Metric.diam (X : Set (ℝ × ℝ)))) * W κ i :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hc))
        (by dsimp only [W, referenceUV_steinerWeight]; positivity)
    _ ≤ W (κ+c/2) i := by
      have he (κ : ℝ) : referenceUV_steinerWeight κ (X.image (fun u => s • u)) = W κ i := by
        dsimp only [X, W]
        simp only [Finset.image_image, Function.comp_def]
      simpa only [he] using referencePlanar_mul_scaledDiamReserve_steinerWeight_le X hX s κ c hs hc

end TiltedIsing.Impl.RG
