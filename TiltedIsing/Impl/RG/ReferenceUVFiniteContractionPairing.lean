-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing

/-! # Complex pairing of a finite sum of connected contractions -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Transfer every summand of a finite contraction expansion to its
paired cumulant. Arity, input charts, and the retained-slot map can
vary with the pattern. The real scalar weights include signed choices
and the formal exponential factorials. -/
theorem referenceUV_finiteContractions_complexPair_cumulant
    {I Z : Type*} [MeasurableSpace Z] (s : Finset I) (w : I → ℝ)
    {n d : ℕ} (r : I → ℕ) {X : ∀ a, Fin (r a) → Type*}
    [∀ a i, MeasurableSpace (X a i)]
    (μ : ∀ a i, VectorMeasure (X a i) ℂ) [∀ a i, IsFiniteMeasure (μ a i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ) (v : ∀ a i, X a i → GaussianExternalAlgebra n d)
    (read : I → Algebra d →ₗ[ℂ] ℂ)
    {J : Type*} [Fintype J] (b : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    (keep : ∀ a, (∀ i, X a i) → Z) (hkeep : ∀ a ∈ s, Measurable (keep a))
    (g : Z → ℂ) (hg : Measurable g) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K)
    (φ : ∀ a i, X a i → ℂ) (ht : ∀ a ∈ s, ∀ x, g (keep a x) = ∏ i, φ a i (x i))
    (hv : ∀ a ∈ s, ∀ i j, (μ a i).Integrable (fun z => φ a i z • b.coord j (v a i z))) :
    let τ := fun a => referenceUV_coefficientProduct (μ a)
    let D := fun a x => read a (gaussianCovarianceJointCumulant C (fun i => v a i (x i)))
    let W := fun a => ((τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)).map (keep a)
    (∀ a ∈ s, (τ a).Integrable (D a)) →
    (∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ a ∈ s, w a • W a]) =
      ∑ a ∈ s, (w a : ℂ) * read a (gaussianCovarianceJointCumulant C (fun i =>
        ∑ j, (∫ᵛ z, (φ a i z • b.coord j (v a i z))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ a i]) • b j)) := by
  intro τ D W hD
  have hW (a : I) (ha : a ∈ s) : (w a • W a).Integrable g := by
    have : IsFiniteMeasure
        ((τ a).withDensity (D a) (ContinuousLinearMap.mul ℝ ℂ)).variation :=
      referenceUV_withComplexDensity_finiteVariation _ _ (hD a ha)
    have : IsFiniteMeasure (w a • W a).variation := by
      unfold W
      infer_instance
    exact Integrable.of_bound hg.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure hW]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
  exact congrArg ((w a : ℂ) * ·)
    (referenceUV_coefficientProduct_pushforward_complexPair_cumulant (μ a) C
      (v a) (read a) b (keep a) (hkeep a ha) g hg K hK (φ a) (ht a ha)
      (hv a ha) (hD a ha))

end TiltedIsing.Impl.RG
