-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.Tactic

/-! # Pairing of contracted coefficient measures

The spatial contraction weights the product of
the incoming measures before projecting onto the surviving slots.
For a finite Fourier expansion, its pairing is the contraction of
the separately paired incoming coefficients.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem integrableBounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℂ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, ‖f x‖ ≤ K) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (Filter.Eventually.of_forall hK)

/-- Contract two coefficient measures in one chart and project onto
the surviving positions. The product and weighting retain diagonal mass. -/
@[expose] noncomputable def referenceUV_contractCoefficients
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    (C : X × Y → ℂ) (keep : X × Y → Z) : VectorMeasure Z ℂ :=
  ((μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).withDensity C
    (ContinuousLinearMap.mul ℝ ℂ)).map keep

/-- Fubini for a bounded measurable contraction density and a test
pulled back from the surviving slots. -/
theorem referenceUV_contractCoefficients_pair
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (C : X × Y → ℂ) (hC : Measurable C) (K : ℝ) (hK : ∀ z, ‖C z‖ ≤ K)
    (keep : X × Y → Z) (hkeep : Measurable keep)
    (g : Z → ℝ) (hg : Measurable g) (R : ℝ) (hR : ∀ z, ‖g z‖ ≤ R) :
    (∫ᵛ z, g z ∂•(referenceUV_contractCoefficients μ ν C keep)) =
      ∫ᵛ x, (∫ᵛ y, (g (keep (x,y)) • C (x,y)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hD : (μ.prod ν B).Integrable C := integrableBounded _ C hC K hK
  have hF : Integrable (fun z => g (keep z) • C z) (μ.variation.prod ν.variation) := by
    refine integrableBounded _ _ ((hg.comp hkeep).smul hC) (R*K) fun z => ?_
    rw [norm_smul]
    exact mul_le_mul (hR _) (hK z) (norm_nonneg _) ((norm_nonneg _).trans (hR (keep z)))
  unfold referenceUV_contractCoefficients
  rw [referenceUV_integral_weightedPushforward _ _ hD keep hkeep g hg R hR]
  exact VectorMeasure.integral_prod hF (fun a b c => by
    simp only [B, ContinuousLinearMap.mul_apply']
    ring)

/-- A constant complex factor can be pulled out of a coefficient pairing. -/
theorem referenceUV_pair_const_mul {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (a : X → ℂ) (ha : μ.Integrable a) (c : ℂ) :
    (∫ᵛ x, (c * a x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      c * ∫ᵛ x, a x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := B c
  change (∫ᵛ x, T (a x) ∂[B; μ]) = T (∫ᵛ x, a x ∂[B; μ])
  rw [VectorMeasure.integral_continuousLinearMap_comp ha,
    VectorMeasure.continuousLinearMap_apply_integral ha]
  congr 1
  ext p q
  simp only [B, T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply']
  ring

/-- Testing a separated product factors the complex vector integral. -/
theorem referenceUV_pair_separated
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (a : X → ℂ) (b : Y → ℂ)
    (ha : μ.Integrable a) (hb : ν.Integrable b) :
    (∫ᵛ z, a z.1 * b z.2 ∂[ContinuousLinearMap.mul ℝ ℂ;
      μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)]) =
      (∫ᵛ x, a x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) *
        ∫ᵛ y, b y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hab : Integrable (fun z : X × Y => a z.1 * b z.2) (μ.variation.prod ν.variation) :=
    ha.mul_prod hb
  rw [VectorMeasure.integral_prod (A := B) (B := B) (C := B) (D := B) hab
    (fun x y z => by simp only [B, ContinuousLinearMap.mul_apply']; ring)]
  have hinner (x : X) :
      (∫ᵛ y, (a x * b y) ∂[B; ν]) = a x * ∫ᵛ y, b y ∂[B; ν] := by
    exact referenceUV_pair_const_mul ν b hb (a x)
  simp_rw [hinner, mul_comm (a _) (∫ᵛ y, b y ∂[B; ν])]
  rw [referenceUV_pair_const_mul μ a ha, mul_comm]

/-- When the pulled-back test and contraction density together have a
finite separated expansion, each summand is a product of incoming
pairings. This applies to Fourier phases on the deleted slots and
product tests on the surviving slots. -/
theorem referenceUV_contractCoefficients_pair_of_separated
    {X Y Z I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (C : X × Y → ℂ) (hC : (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).Integrable C)
    (keep : X × Y → Z) (hkeep : Measurable keep)
    (g : Z → ℝ) (hg : Measurable g) (R : ℝ) (hR : ∀ z, ‖g z‖ ≤ R)
    (s : Finset I) (a : I → X → ℂ) (b : I → Y → ℂ)
    (ha : ∀ i ∈ s, μ.Integrable (a i)) (hb : ∀ i ∈ s, ν.Integrable (b i))
    (h : ∀ x y, g (keep (x,y)) • C (x,y) = ∑ i ∈ s, a i x * b i y) :
    (∫ᵛ z, g z ∂•(referenceUV_contractCoefficients μ ν C keep)) =
      ∑ i ∈ s, (∫ᵛ x, a i x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) *
        ∫ᵛ y, b i y ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  unfold referenceUV_contractCoefficients
  rw [referenceUV_integral_weightedPushforward _ _ hC keep hkeep g hg R hR]
  simp_rw [show ∀ p : X × Y, g (keep p) • C p = ∑ i ∈ s, a i p.1 * b i p.2
    from fun p => h p.1 p.2]
  rw [VectorMeasure.integral_finsetSum s (fun i hi => (ha i hi).mul_prod (hb i hi) |>.prod_vectorMeasure)]
  exact Finset.sum_congr rfl fun i hi => referenceUV_pair_separated μ ν _ _ (ha i hi) (hb i hi)

/-- The same Fourier expansion contracts both marked slots of a
single coefficient. This covers the self-contraction in the shell step. -/
theorem referenceUV_traceCoefficients_pair_of_separated
    {X Z I : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ)
    (C : X → ℂ) (hC : μ.Integrable C)
    (keep : X → Z) (hkeep : Measurable keep)
    (g : Z → ℝ) (hg : Measurable g) (R : ℝ) (hR : ∀ z, ‖g z‖ ≤ R)
    (s : Finset I) (a : I → X → ℂ)
    (ha : ∀ i ∈ s, μ.Integrable (a i))
    (h : ∀ x, g (keep x) • C x = ∑ i ∈ s, a i x) :
    (∫ᵛ z, g z ∂•((μ.withDensity C (ContinuousLinearMap.mul ℝ ℂ)).map keep)) =
      ∑ i ∈ s, ∫ᵛ x, a i x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [referenceUV_integral_weightedPushforward _ _ hC keep hkeep g hg R hR]
  simp_rw [h]
  exact VectorMeasure.integral_finsetSum s ha

/-- Product of density representations, with the full product law
before weighting. This also applies when either base law has atoms. -/
theorem referenceUV_coefficientProduct_of_densities
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (f : X → ℂ) (g : Y → ℂ) (hf : Integrable f m) (hg : Integrable g n) :
    (m.withDensityᵥ f).prod (n.withDensityᵥ g) (ContinuousLinearMap.mul ℝ ℂ) =
      (m.prod n).withDensityᵥ (fun p : X × Y => f p.1 * g p.2) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  rw [withDensityᵥ_apply (hf.mul_prod hg) (hs.prod ht),
    withDensityᵥ_apply hf hs, withDensityᵥ_apply hg ht,
    setIntegral_prod_mul, ContinuousLinearMap.mul_apply']

end TiltedIsing.Impl.RG
