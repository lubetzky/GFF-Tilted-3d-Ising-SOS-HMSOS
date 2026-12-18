-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Testing a product of Haar-restored incoming measures -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem boundedHaar_prod_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure Y) [IsFiniteMeasure m] (μ : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation] (F : Y × X → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ p, ‖F p‖ ≤ B) :
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ p, F p ∂[M; (m.withDensityᵥ (fun _ => (1 : ℂ))).prod μ M]) =
      ∫ᵛ x, (∫ z, F (z,x) ∂m) ∂[M; μ] := by
  intro M
  let haar := m.withDensityᵥ (fun _ => (1 : ℂ))
  have hHaar : haar.variation = m := by
    dsimp only [haar]
    rw [Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  have : IsFiniteMeasure haar.variation := hHaar.symm ▸ inferInstance
  have hi : Integrable F (haar.variation.prod μ.variation) :=
    Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  change (∫ᵛ p, F p ∂[M; haar.prod μ M]) = _
  rw [VectorMeasure.integral_prod_symm (A := M) (B := M) (C := M) hi
    (by intro a b c; simp only [M, ContinuousLinearMap.mul_apply']; ring)]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with x
  simpa only [mul_one] using referenceUV_pair_withDensityᵥ m (fun _ => (1 : ℂ))
    (integrable_const _) (fun z => F (z,x)) (hF.comp (measurable_id.prodMk measurable_const))
      B (fun z => hB (z,x))

private theorem coefficientMeasure_ext_of_separated {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : VectorMeasure (∀ i, X i) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ (g : ∀ i, X i → ℂ), (∀ i, Measurable (g i)) → (∀ i x, ‖g i x‖ ≤ 1) →
      (∫ᵛ x, (∏ i, g i (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∫ᵛ x, (∏ i, g i (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) : μ = ν := by
  classical
  have hrect (A : ∀ i, Set (X i)) (hA : ∀ i, MeasurableSet (A i)) :
      μ (Set.univ.pi A) = ν (Set.univ.pi A) := by
    let g i := (A i).indicator (fun _ => (1 : ℂ))
    have hg : ∀ i, Measurable (g i) := fun i => measurable_const.indicator (hA i)
    have hb : ∀ i x, ‖g i x‖ ≤ 1 := by
      intro i x
      by_cases hx : x ∈ A i <;> simp [g, hx]
    have he : (fun x => ∏ i, g i (x i)) = (Set.univ.pi A).indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : ∀ i, x i ∈ A i
      · simp [g, hx, Set.mem_pi]
      · push Not at hx
        obtain ⟨i, hi⟩ := hx
        have hn : x ∉ Set.univ.pi A := fun h => hi (h i (Set.mem_univ i))
        rw [Set.indicator_of_notMem hn, Finset.prod_eq_zero (Finset.mem_univ i)]
        exact Set.indicator_of_notMem hi _
    simpa only [he, VectorMeasure.integral_indicator_const _ (MeasurableSet.univ_pi hA),
      ContinuousLinearMap.mul_apply', one_mul] using h g hg hb
  refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_pi.symm isPiSystem_pi ?_
  · rintro _ ⟨A, hA, rfl⟩
    exact hrect A (fun i => hA i (Set.mem_univ i))
  · simpa using hrect (fun _ => Set.univ) (fun _ => MeasurableSet.univ)

private theorem coefficientProduct_pair_of_Haar
    {n : ℕ} {T : Type*} {X : Fin n → Type*} [MeasureSpace T] [IsFiniteMeasure (volume : Measure T)]
    [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (R₀ : ∀ i, T × X i → X i) (hR₀ : ∀ i, Measurable (R₀ i))
    (s₀ : ∀ i, T × X i → ℂ) (hs₀ : ∀ i, Measurable (s₀ i))
    (hsn₀ : ∀ i p, ‖s₀ i p‖ = 1)
    (hrest : ∀ i (g : X i → ℂ), Measurable g → (∀ x, ‖g x‖ ≤ 1) →
      (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; ν i]) =
        ∫ᵛ x, (∫ z : T, g (R₀ i (z,x)) * s₀ i (z,x))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ i])
    (F : (∀ i, X i) → ℂ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let M := ContinuousLinearMap.mul ℝ ℂ
    let m := Measure.pi (fun _ : Fin n => (volume : Measure T))
    (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct ν]) =
      ∫ᵛ x, (∫ z : Fin n → T, F (fun i => R₀ i (z i,x i)) *
          (∏ i, s₀ i (z i,x i)) ∂m)
        ∂[M; referenceUV_coefficientProduct μ] := by
  classical
  intro M m
  let Z := Fin n → T
  let R (p : Z × (∀ i, X i)) i := R₀ i (p.1 i,p.2 i)
  let s (i : Fin n) (z : T) (x : X i) := s₀ i (z,x)
  let S (p : Z × (∀ i, X i)) := ∏ i, s i (p.1 i) (p.2 i)
  let ρ := referenceUV_coefficientProduct μ
  let σ := referenceUV_coefficientProduct ν
  let τ := (m.withDensityᵥ (fun _ => (1 : ℂ))).prod ρ M
  have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite μ
  have hm : IsFiniteMeasure m := by dsimp only [m]; infer_instance
  have hp (i : Fin n) : Measurable (fun p : Z × (∀ i, X i) => (p.1 i,p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hR : Measurable R := Measurable.of_eval fun i => (hR₀ i).comp (hp i)
  have hS : Measurable S := Finset.measurable_prod _ (fun i _ => (hs₀ i).comp (hp i))
  have hsn (i : Fin n) (z : T) (x : X i) : ‖s i z x‖ = 1 := hsn₀ i (z,x)
  have hSn (p : Z × (∀ i, X i)) : ‖S p‖ = 1 := by
    simp only [S, norm_prod, hsn, Finset.prod_const_one]
  have hτ : IsFiniteMeasure τ.variation := by
    have hHaar : (m.withDensityᵥ (fun _ => (1 : ℂ))).variation = m := by
      rw [Measure.variation_withDensityᵥ (integrable_const _)]
      simp
    have : IsFiniteMeasure (m.withDensityᵥ (fun _ => (1 : ℂ))).variation := hHaar.symm ▸ hm
    dsimp only [τ]
    infer_instance
  have hiS : τ.Integrable S :=
    Integrable.of_bound hS.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => (hSn p).le)
  have hpair (G : (∀ i, X i) → ℂ) (hG : Measurable G) (C : ℝ) (hC : ∀ x, ‖G x‖ ≤ C) :
      (∫ᵛ x, G x ∂[M; (τ.withDensity S M).map R]) =
        ∫ᵛ x, (∫ z, G (R (z,x)) * S (z,x) ∂m) ∂[M; ρ] := by
    rw [referenceUV_pair_weightedPushforward τ S hiS R hR G hG C hC]
    refine boundedHaar_prod_pair m ρ _ ((hG.comp hR).mul hS) C ?_
    intro p
    simpa only [norm_mul, hSn, mul_one] using hC (R p)
  have hμ : σ = (τ.withDensity S M).map R := by
    have : IsFiniteMeasure σ.variation := referenceUV_coefficientProduct_finite _
    have : IsFiniteMeasure ((τ.withDensity S M).map R).variation := by
      have := referenceUV_withComplexDensity_finiteVariation τ S hiS
      infer_instance
    apply coefficientMeasure_ext_of_separated
    intro g hg hb
    have hG : Measurable (fun x : ∀ i, X i => ∏ i, g i (x i)) :=
      Finset.measurable_prod Finset.univ (fun i _ => (hg i).comp (measurable_pi_apply i))
    have hG₁ (x : ∀ i, X i) : ‖∏ i, g i (x i)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i _)
    change (∫ᵛ x, (∏ i, g i (x i)) ∂[M; σ]) = _
    rw [hpair (fun x => ∏ i, g i (x i)) hG 1 hG₁]
    have hsplit (x : ∀ i, X i) :
        (∫ z, (∏ i, g i (R (z,x) i)) * S (z,x) ∂m) =
          ∏ i, ∫ z : T, g i (R₀ i (z,x i)) * s i z (x i) := by
      simp_rw [S, ← Finset.prod_mul_distrib]
      exact integral_fintype_prod_eq_prod (fun i z => g i (R₀ i (z,x i)) * s i z (x i))
    simp_rw [hsplit]
    have hgi (i : Fin n) : (ν i).Integrable (g i) :=
      Integrable.of_bound (hg i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb i))
    have hi (i : Fin n) : (μ i).Integrable
        (fun x => ∫ z : T, g i (R₀ i (z,x)) * s i z x) := by
      have hmeas : Measurable (fun p : X i × T =>
          g i (R₀ i (p.2,p.1)) * s i p.2 p.1) :=
        ((hg i).comp ((hR₀ i).comp measurable_swap)).mul
          ((hs₀ i).comp measurable_swap)
      apply Integrable.of_bound hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (1 * (volume : Measure T).real Set.univ)
      filter_upwards with x
      apply norm_integral_le_of_norm_le_const
      filter_upwards with z
      simpa only [norm_mul, hsn, mul_one] using hb i (R₀ i (z,x))
    rw [referenceUV_coefficientProduct_pair _ _ hgi, referenceUV_coefficientProduct_pair μ _ hi]
    exact Finset.prod_congr rfl (fun i _ => hrest i (g i) (hg i) (hb i))
  change (∫ᵛ x, F x ∂[M; σ]) = _
  rw [hμ]
  exact hpair F hF B hB

/-- A bounded joint test of the Haar-restored inputs pairs with the pinned
product after inserting the signed lifts and integrating their translations. -/
theorem referencePlanar_restoredCoefficientProduct_complexPair
    {n : ℕ} (L : ℝ) [Fact (0 < L)] {f q : Fin n → ℕ}
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let M := ContinuousLinearMap.mul ℝ ℂ
    let T := ReferenceUVSquareTorus L
    let m := Measure.pi (fun _ : Fin n => (volume : Measure T))
    (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (μ i))]) =
      ∫ᵛ x, (∫ z : Fin n → T, F (fun i => referenceUV_restoreLift L (z i,x i)) *
          (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages L (z i,x i))) ∂m)
        ∂[M; referenceUV_coefficientProduct μ] := by
  have (i : Fin n) : IsFiniteMeasure (referenceUV_restoreCoefficient L (μ i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L (μ i))
  exact coefficientProduct_pair_of_Haar μ (fun i => referenceUV_restoreCoefficient L (μ i))
    (fun _ => referenceUV_restoreLift L) (fun _ => referenceUV_restoreLift_measurable L)
    (fun _ p => referenceUV_liftSign (referenceUV_restoreLiftImages L p))
    (fun _ => (measurable_of_countable referenceUV_liftSign).comp (referenceUV_restoreLiftImages_measurable L))
    (fun _ p => by
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L p)))
    (fun i g hg hb => referenceUV_restoreCoefficient_complexPair L (μ i) g hg 1 hb) F hF B hB

end TiltedIsing.Impl.RG
