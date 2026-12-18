-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

/-! # Weighted variation of the placed shell measures

The independently restored inputs are estimated by the product of
their variations. The projection and signed chart transport preserve
the bound with the weight pulled back to all incoming coordinates.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The product of complex coefficient measures is dominated by the
product of the input variations, with constant one. -/
theorem referenceUV_coefficientProduct_variation_le
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation] :
    (referenceUV_coefficientProduct μ).variation ≤ Measure.pi fun i => (μ i).variation := by
  induction n with
  | zero =>
    rw [referenceUV_coefficientProduct, Measure.pi_of_empty _ (fun i => Fin.elim0 i)]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove X (0 : Fin (n+1))
    let B := ContinuousLinearMap.mul ℝ ℂ
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i))
    let η := Measure.pi (fun i : Fin n => (μ ((0 : Fin (n+1)).succAbove i)).variation)
    have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite _
    have hρ : ρ.variation ≤ η := ih _
    have hB : ‖B‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    have hprod : ((μ 0).prod ρ B).variation ≤ (μ 0).variation.prod η := by
      refine VectorMeasure.variation_prod_le.trans ?_
      have hscale : ‖B‖ₑ • (μ 0).variation.prod ρ.variation ≤ (μ 0).variation.prod ρ.variation := by
        intro S
        rw [Measure.smul_apply, smul_eq_mul]
        exact mul_le_of_le_one_left' hB
      exact hscale.trans (Measure.prod_mono le_rfl hρ)
    change (((μ 0).prod ρ B).map e.symm).variation ≤ _
    refine VectorMeasure.variation_map_le.trans ((Measure.map_mono hprod e.symm.measurable).trans_eq ?_)
    exact ((measurePreserving_piFinSuccAbove (fun i => (μ i).variation) 0).symm e).map_eq

/-- Taking variation after a weighted pushforward is bounded by
the test pulled back with the absolute density. -/
theorem referenceUV_weightedVariation_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (p : X → Y) (hp : Measurable p) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y, w y ∂((μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map p).variation) ≤
      ∫⁻ x, ‖D x‖ₑ * w (p x) ∂μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have ht : (μ.transpose B).variation = μ.variation :=
    VectorMeasure.variation_transpose_eq μ B (by intro a b; simp [B, nnnorm_mul])
  calc
    _ ≤ ∫⁻ y, w y ∂(μ.withDensity D B).variation.map p :=
      lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ x, w (p x) ∂(μ.variation.withDensity fun x => ‖D x‖ₑ) := by
      rw [lintegral_map hw hp,
        VectorMeasure.variation_withDensity hD (by intro a b; simp [B, nnnorm_mul]), ht]
    _ = _ := lintegral_withDensity_eq_lintegral_mul₀ hD.aestronglyMeasurable.enorm (hw.comp hp).aemeasurable

/-- For an actual compatible placement, taking variation after
re-anchoring is bounded by a single weighted integral of its spatial
cumulant over the product of the incoming absolute measures. -/
theorem referenceUV_torusShellPlacement_wrappedVariation_le
    {b d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h k : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r' q' f' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ)
    (a : Fin f ⊕ Fin q) (w : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (hw : Measurable w) :
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M k n (j i)
    let D := fun (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, w y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∫⁻ x, ‖D x‖ₑ * w (referenceUV_wrapReanchor L a (keep x)) ∂
        Measure.pi (fun i => (μ i).variation) := by
  classical
  intro μ D keep ν
  have (i : Fin b) : IsFiniteMeasure (μ i).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv (χ i) (β i) M k n (j i)
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let basis := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  have hD : (referenceUV_coefficientProduct μ).Integrable D :=
    (referenceUV_torusShellPlacement_integrable L hL M h k n v hv r' q' f' χ β j κ E
      basis read (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp)).2
  have hk : Measurable keep := referenceUV_torusRetainedSlots_measurable _ e t
  have ha := referenceUV_wrapReanchor_measurable L a
  calc
    _ ≤ ∫⁻ y, w y ∂ν.variation.map (referenceUV_wrapReanchor L a) :=
      lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L a ν) le_rfl
    _ = ∫⁻ y, w (referenceUV_wrapReanchor L a y) ∂ν.variation := lintegral_map hw ha
    _ ≤ ∫⁻ x, ‖D x‖ₑ * w (referenceUV_wrapReanchor L a (keep x)) ∂
        (referenceUV_coefficientProduct μ).variation :=
      referenceUV_weightedVariation_map _ D hD keep hk _ (hw.comp ha)
    _ ≤ _ := lintegral_mono' (referenceUV_coefficientProduct_variation_le μ) le_rfl

end TiltedIsing.Impl.RG
