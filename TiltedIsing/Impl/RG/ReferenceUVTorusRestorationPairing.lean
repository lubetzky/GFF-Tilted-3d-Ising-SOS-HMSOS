-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Bounded tests of a Haar-restored pinned coefficient -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Testing a Haar-restored coefficient is the integral of the signed
test over the common translation and the original pinned measure. -/
theorem referenceUV_restoreCoefficient_complexPair
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ x, ‖g x‖ ≤ K) :
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]) =
      ∫ᵛ x, (∫ a : ReferenceUVSquareTorus L, g (referenceUV_restoreLift L (a,x)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := ReferenceUVSquareTorus L
  let X := (Fin f ⊕ Fin q) → ℝ × ℝ
  let ξ := referenceUV_haarCoefficient L
  let τ := ξ.prod μ B
  let D (p : T × X) := referenceUV_liftSign (referenceUV_restoreLiftImages L p)
  let F (p : T × X) := g (referenceUV_restoreLift L p) * D p
  have hξ : ξ.variation = volume := by
    unfold ξ referenceUV_haarCoefficient
    rw [Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  haveI : IsFiniteMeasure ξ.variation := by rw [hξ]; infer_instance
  haveI : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  have hDm : Measurable D := (measurable_of_countable (referenceUV_liftSign (f := f) (q := q))).comp
    (referenceUV_restoreLiftImages_measurable L)
  have hDn (p : T × X) : ‖D p‖ = 1 := by
    simpa only [D, toReal_enorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L p))
  have hi : τ.Integrable D := Integrable.of_bound hDm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => (hDn p).le)
  have hFm : Measurable F := (hg.comp (referenceUV_restoreLift_measurable L)).mul hDm
  have hFn (p : T × X) : ‖F p‖ ≤ K := by
    unfold F
    rw [norm_mul, hDn, mul_one]
    exact hK _
  have hF : Integrable F (ξ.variation.prod μ.variation) :=
    Integrable.of_bound hFm.aestronglyMeasurable K (Filter.Eventually.of_forall hFn)
  unfold referenceUV_restoreCoefficient
  dsimp only
  rw [referenceUV_pair_weightedPushforward τ D hi _ (referenceUV_restoreLift_measurable L) g hg K hK]
  change (∫ᵛ p, F p ∂[B; ξ.prod μ B]) = _
  rw [VectorMeasure.integral_prod_symm (A := B) (B := B) (C := B) hF (by
    intro x y z
    simp [B, mul_assoc])]
  congr 1
  funext x
  unfold ξ referenceUV_haarCoefficient
  rw [referenceUV_pair_withDensityᵥ _ _ (integrable_const _)
    (fun a => F (a,x)) (hFm.comp (measurable_id.prodMk measurable_const)) K (fun a => hFn (a,x))]
  simp [F, D]
  rfl

private theorem bounded_integrable {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] {f : X → ℂ} (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable K (Filter.Eventually.of_forall hK)

private theorem integral_vectorIntegral_swap
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) [IsFiniteMeasure m] (ν : VectorMeasure Y ℂ) [IsFiniteMeasure ν.variation]
    (f : X × Y → ℂ) (hf : Measurable f) (K : ℝ) (hK : ∀ p, ‖f p‖ ≤ K) :
    (∫ a, ∫ᵛ y, f (a,y) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] ∂m) =
      ∫ᵛ y, (∫ a, f (a,y) ∂m) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let μ := m.withDensityᵥ (fun _ => (1 : ℂ))
  have hμ : μ.variation = m := by
    unfold μ
    rw [Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  haveI : IsFiniteMeasure μ.variation := by rw [hμ]; infer_instance
  let F (a : X) := ∫ᵛ y, f (a,y) ∂[B; ν]
  have hFm : Measurable F := hf.stronglyMeasurable.integral_vectorMeasure_prod_right'.measurable
  have hFn (a : X) : ‖F a‖ ≤ K * ‖B‖ * ν.variation.real Set.univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => hK (a,y))
  have hpair (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : ∀ a, ‖g a‖ ≤ M) :
      (∫ᵛ a, g a ∂[B; μ]) = ∫ a, g a ∂m := by
    unfold μ
    simpa only [mul_one] using referenceUV_pair_withDensityᵥ m (fun _ => (1 : ℂ))
      (integrable_const _) g hg M hM
  have hi : Integrable f (μ.variation.prod ν.variation) := bounded_integrable _ hf K hK
  change (∫ a, F a ∂m) = _
  rw [← hpair F hFm _ hFn]
  unfold F
  rw [VectorMeasure.integral_integral_swap (f := fun a y => f (a,y)) (B := B) (C := B)
    (A := B) (D := B) hi (by intro x y z; simp only [B, ContinuousLinearMap.mul_apply']; ring)]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with y
  exact hpair _ (hf.comp (measurable_id.prodMk measurable_const)) K (fun a => hK (a,y))

/-- Pairing a product of two restored coefficients leaves one Haar
integration variable for each incoming common translation. -/
theorem referenceUV_doubleRestoration_complexPair
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)]
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin q₁) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin q₂) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (g : (((Fin f₁ ⊕ Fin q₁) → ℝ × ℝ) × ((Fin f₂ ⊕ Fin q₂) → ℝ × ℝ)) → ℂ)
    (hg : Measurable g) (K : ℝ) (hK : ∀ p, ‖g p‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ z, g z ∂[B; (referenceUV_restoreCoefficient L μ).prod (referenceUV_restoreCoefficient L ν) B]) =
      ∫ᵛ x, (∫ᵛ y, (∫ a : ReferenceUVSquareTorus L, ∫ b : ReferenceUVSquareTorus L,
        g (referenceUV_restoreLift L (a,x), referenceUV_restoreLift L (b,y)) *
          (referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x)) *
            referenceUV_liftSign (referenceUV_restoreLiftImages L (b,y))))
        ∂[B; ν]) ∂[B; μ] := by
  intro B
  let T := ReferenceUVSquareTorus L
  let X := (Fin f₁ ⊕ Fin q₁) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin q₂) → ℝ × ℝ
  let μ' := referenceUV_restoreCoefficient L μ
  let ν' := referenceUV_restoreCoefficient L ν
  haveI : IsFiniteMeasure μ'.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L μ)
  haveI : IsFiniteMeasure ν'.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L ν)
  let F (x : X) := ∫ᵛ y, g (x,y) ∂[B; ν']
  have hFm : Measurable F := hg.stronglyMeasurable.integral_vectorMeasure_prod_right'.measurable
  have hFn (x : X) : ‖F x‖ ≤ K * ‖B‖ * ν'.variation.real Set.univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => hK (x,y))
  have hi : Integrable g (μ'.variation.prod ν'.variation) := bounded_integrable _ hg K hK
  rw [VectorMeasure.integral_prod (A := B) (D := B) (B := B) (C := B) hi
    (by intro a b c; simp only [B, ContinuousLinearMap.mul_apply']; ring)]
  change (∫ᵛ x, F x ∂[B; referenceUV_restoreCoefficient L μ]) = _
  rw [referenceUV_restoreCoefficient_complexPair L μ F hFm _ hFn]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  let R₁ (a : T) := referenceUV_restoreLift L (a,x)
  let S₁ (a : T) := referenceUV_liftSign (referenceUV_restoreLiftImages L (a,x))
  let R₂ (b : T) (y : Y) := referenceUV_restoreLift L (b,y)
  let S₂ (b : T) (y : Y) := referenceUV_liftSign (referenceUV_restoreLiftImages L (b,y))
  have hR₁ : Measurable R₁ := (referenceUV_restoreLift_measurable L).comp
    (measurable_id.prodMk measurable_const)
  have hS₁ : Measurable S₁ := (measurable_of_countable (referenceUV_liftSign (f := f₁) (q := q₁))).comp
    ((referenceUV_restoreLiftImages_measurable L).comp (measurable_id.prodMk measurable_const))
  have signNorm {f q : ℕ} (p : Fin f ⊕ Fin q → ℤ × ℤ) : ‖referenceUV_liftSign p‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (referenceUV_liftSign_enorm p)
  let H (p : (T × Y) × T) :=
    g (R₁ p.1.1, R₂ p.2 p.1.2) * (S₁ p.1.1 * S₂ p.2 p.1.2)
  have hH : Measurable H := by
    have hp : Measurable (fun p : (T × Y) × T => (p.2,p.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    exact (hg.comp ((hR₁.comp (measurable_fst.comp measurable_fst)).prodMk
      ((referenceUV_restoreLift_measurable L).comp hp))).mul
      ((hS₁.comp (measurable_fst.comp measurable_fst)).mul
        ((measurable_of_countable (referenceUV_liftSign (f := f₂) (q := q₂))).comp ((referenceUV_restoreLiftImages_measurable L).comp hp)))
  have hHn (p : (T × Y) × T) : ‖H p‖ ≤ K := by
    simpa only [H, S₁, S₂, norm_mul, signNorm, mul_one] using hK (R₁ p.1.1, R₂ p.2 p.1.2)
  let J (p : T × Y) := ∫ b : T, H (p,b)
  have hJ : Measurable J := hH.stronglyMeasurable.integral_prod_right'.measurable
  have hJn (p : T × Y) : ‖J p‖ ≤ K * (volume : Measure T).real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => hHn (p,b))
  change (∫ a : T, F (R₁ a) * S₁ a) = ∫ᵛ y, (∫ a : T, J (a,y)) ∂[B; ν]
  rw [← integral_vectorIntegral_swap volume ν J hJ _ hJn]
  apply integral_congr_ae
  filter_upwards [] with a
  unfold F J
  have hinner := referenceUV_restoreCoefficient_complexPair L ν (fun y => g (R₁ a,y))
    (hg.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (R₁ a,y))
  change (∫ᵛ y, g (R₁ a,y) ∂[B; ν']) =
    ∫ᵛ y, (∫ b : T, g (R₁ a,R₂ b y) * S₂ b y) ∂[B; ν] at hinner
  rw [hinner]
  simp_rw [show ∀ y b, H ((a,y),b) = S₁ a * (g (R₁ a,R₂ b y) * S₂ b y) by
    intro y b
    unfold H
    ring, integral_const_mul]
  rw [referenceUV_pair_const_mul]
  · ring
  · refine bounded_integrable _ ?_ (K * (volume : Measure T).real Set.univ) ?_
    · have hm : Measurable (fun p : Y × T => g (R₁ a, R₂ p.2 p.1) * S₂ p.2 p.1) :=
        (hg.comp (measurable_const.prodMk
          ((referenceUV_restoreLift_measurable L).comp measurable_swap))).mul
            ((measurable_of_countable (referenceUV_liftSign (f := f₂) (q := q₂))).comp
              ((referenceUV_restoreLiftImages_measurable L).comp measurable_swap))
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure T))).measurable
    · intro y
      apply norm_integral_le_of_norm_le_const
      filter_upwards [] with b
      simpa only [S₂, norm_mul, signNorm, mul_one] using hK (R₁ a,R₂ b y)

end TiltedIsing.Impl.RG
