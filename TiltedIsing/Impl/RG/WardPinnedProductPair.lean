-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
import all TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- Product restoration with separate translation measures in each slot.
A fixed slot uses a Dirac translation, while an ordinary slot uses Haar
measure. The identity retains the complex signs of the restoration. -/
theorem wardCoefficientProduct_pair_of_slotMeasures
    {n : ℕ} {T : Type*} {X : Fin n → Type*} [MeasurableSpace T]
    (m₀ : Fin n → Measure T) [∀ i, IsFiniteMeasure (m₀ i)]
    [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, VectorMeasure (X i) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (R₀ : ∀ i, T × X i → X i) (hR₀ : ∀ i, Measurable (R₀ i))
    (s₀ : ∀ i, T × X i → ℂ) (hs₀ : ∀ i, Measurable (s₀ i))
    (hsn₀ : ∀ i p, ‖s₀ i p‖ = 1)
    (hrest : ∀ i (g : X i → ℂ), Measurable g → (∀ x, ‖g x‖ ≤ 1) →
      (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; ν i]) =
        ∫ᵛ x, (∫ z : T, g (R₀ i (z,x)) * s₀ i (z,x) ∂m₀ i)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ i])
    (F : (∀ i, X i) → ℂ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let M := ContinuousLinearMap.mul ℝ ℂ
    let m := Measure.pi m₀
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
          ∏ i, ∫ z : T, g i (R₀ i (z,x i)) * s i z (x i) ∂m₀ i := by
      simp_rw [S, ← Finset.prod_mul_distrib]
      exact integral_fintype_prod_eq_prod (fun i z => g i (R₀ i (z,x i)) * s i z (x i))
    simp_rw [hsplit]
    have hgi (i : Fin n) : (ν i).Integrable (g i) :=
      Integrable.of_bound (hg i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb i))
    have hi (i : Fin n) : (μ i).Integrable
        (fun x => ∫ z : T, g i (R₀ i (z,x)) * s i z x ∂m₀ i) := by
      have hmeas : Measurable (fun p : X i × T =>
          g i (R₀ i (p.2,p.1)) * s i p.2 p.1) :=
        ((hg i).comp ((hR₀ i).comp measurable_swap)).mul
          ((hs₀ i).comp measurable_swap)
      apply Integrable.of_bound hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (1 * (m₀ i).real Set.univ)
      filter_upwards with x
      apply norm_integral_le_of_norm_le_const
      filter_upwards with z
      simpa only [norm_mul, hsn, mul_one] using hb i (R₀ i (z,x))
    rw [referenceUV_coefficientProduct_pair _ _ hgi, referenceUV_coefficientProduct_pair μ _ hi]
    exact Finset.prod_congr rfl (fun i _ => hrest i (g i) (hg i) (hb i))
  change (∫ᵛ x, F x ∂[M; σ]) = _
  rw [hμ]
  exact hpair F hF B hB

end TiltedIsing.Impl.RG.Weak51.WardMerger
