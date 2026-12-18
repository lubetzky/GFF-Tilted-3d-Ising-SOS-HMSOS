-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TiltedIsing.Impl.RG.JetKernelOneStepGram
import Mathlib.Tactic

/-! # Continuum coefficient measure estimates for BBF contractions

In relative coordinates, joining two anchored components introduces
one Haar displacement. The original relative measures can have atoms and can
be supported on any collision diagonal. The residual determinant acts as a
bounded multiplier before projection to the surviving arguments.
-/

public section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Joining two components uses the relative displacement between their
anchors as the third factor. The measurable map restores the chosen root
coordinates and keeps the requested occurrences. -/
@[expose] noncomputable def referenceUV_joinCoefficients
    {X Y G Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ) (m : Measure G)
    (C : G → ℂ) (restore : X × Y × G → Z) : VectorMeasure Z ℂ :=
  (μ.prod (ν.prod (m.withDensityᵥ C) (ContinuousLinearMap.mul ℝ ℂ))
    (ContinuousLinearMap.mul ℝ ℂ)).map restore

/-- A single continuum tree attachment preserves finite variation. -/
theorem referenceUV_joinCoefficients_finite
    {X Y G Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ) (m : Measure G)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (C : G → ℂ) (hC : Integrable C m) (restore : X × Y × G → Z) :
    IsFiniteMeasure (referenceUV_joinCoefficients μ ν m C restore).variation := by
  have : IsFiniteMeasure (m.withDensityᵥ C).variation := by
    rw [Measure.variation_withDensityᵥ hC]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖C x‖ₑ ∂m) < ∞ from hC.2)⟩
  unfold referenceUV_joinCoefficients
  infer_instance

private theorem referenceUV_variation_prod_complex_le
    {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (α : VectorMeasure A ℂ) (δ : VectorMeasure D ℂ)
    [IsFiniteMeasure α.variation] [IsFiniteMeasure δ.variation] :
    (α.prod δ (ContinuousLinearMap.mul ℝ ℂ)).variation ≤ α.variation.prod δ.variation := by
  simpa [ContinuousLinearMap.opENorm_mul] using
    (VectorMeasure.variation_prod_le (μ := α) (ν := δ) (B := ContinuousLinearMap.mul ℝ ℂ))

/-- One spanning-tree edge costs the weighted spatial mass of its
covariance. The weight hypothesis is (2.1) in edge-displacement
coordinates. The two mass factors are integrals against total variation. -/
theorem referenceUV_joinCoefficients_weightedVariation
    {X Y G Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ) (m : Measure G)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (C : G → ℂ) (hC : Integrable C m) (restore : X × Y × G → Z)
    (hr : Measurable restore) (wx : X → ℝ≥0∞) (wy : Y → ℝ≥0∞)
    (wG : G → ℝ≥0∞) (w : Z → ℝ≥0∞)
    (hx : Measurable wx) (hy : Measurable wy) (hG : Measurable wG)
    (hw : Measurable w)
    (hweight : ∀ p, w (restore p) ≤ wx p.1 * (wy p.2.1 * wG p.2.2)) :
    (∫⁻ z, w z ∂(referenceUV_joinCoefficients μ ν m C restore).variation) ≤
      (∫⁻ x, wx x ∂μ.variation) * (∫⁻ y, wy y ∂ν.variation) *
        (∫⁻ d, wG d * ‖C d‖ₑ ∂m) := by
  let ρ := m.withDensityᵥ C
  let B := ContinuousLinearMap.mul ℝ ℂ
  have : IsFiniteMeasure ρ.variation := by
    change IsFiniteMeasure (m.withDensityᵥ C).variation
    rw [Measure.variation_withDensityᵥ hC]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖C x‖ₑ ∂m) < ∞ from hC.2)⟩
  have hvar : (referenceUV_joinCoefficients μ ν m C restore).variation ≤
      (μ.variation.prod (ν.variation.prod ρ.variation)).map restore :=
    VectorMeasure.variation_map_le.trans (Measure.map_mono
      ((referenceUV_variation_prod_complex_le μ (ν.prod ρ B)).trans
        (Measure.prod_mono le_rfl (referenceUV_variation_prod_complex_le ν ρ))) hr)
  calc
    _ ≤ ∫⁻ z, w z ∂(μ.variation.prod (ν.variation.prod ρ.variation)).map restore :=
      lintegral_mono' hvar le_rfl
    _ = ∫⁻ p, w (restore p) ∂(μ.variation.prod (ν.variation.prod ρ.variation)) :=
      lintegral_map hw hr
    _ ≤ ∫⁻ p : X × Y × G, wx p.1 * (wy p.2.1 * wG p.2.2)
        ∂(μ.variation.prod (ν.variation.prod ρ.variation)) := lintegral_mono hweight
    _ = _ := by
      have hinner : Measurable (fun p : Y × G => wy p.1 * wG p.2) := by fun_prop
      have houter : Measurable (fun p : X × Y × G => wx p.1 * (wy p.2.1 * wG p.2.2)) :=
        (hx.comp measurable_fst).mul (hinner.comp measurable_snd)
      rw [lintegral_prod _ houter.aemeasurable]
      simp_rw [lintegral_const_mul _ hinner, lintegral_mul_const _ hx,
        lintegral_prod _ hinner.aemeasurable, lintegral_const_mul _ hG, lintegral_mul_const _ hy]
      rw [show ρ.variation = m.withDensity (fun d => ‖C d‖ₑ) from
        Measure.variation_withDensityᵥ hC,
        lintegral_withDensity_eq_lintegral_mul₀ hC.aestronglyMeasurable.enorm
          hG.aemeasurable]
      have heq : (fun x => ‖C x‖ₑ) * wG = fun x => wG x * ‖C x‖ₑ :=
        funext fun x => mul_comm _ _
      rw [heq, mul_assoc]

/-- Multiplying a coefficient measure by a bounded integrable determinant
and projecting to the surviving coordinates costs at most its uniform
Gram bound times the input weighted mass. -/
theorem referenceUV_projectWeightedVariation_of_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (π : X → Y) (hπ : Measurable π)
    (w : Y → ℝ≥0∞) (W : X → ℝ≥0∞)
    (hw : Measurable w) (hWm : Measurable W) (hW : ∀ x, w (π x) ≤ W x)
    (K : ℝ≥0∞) (hK : ∀ x, ‖D x‖ₑ ≤ K) :
    (∫⁻ y, w y ∂((μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map π).variation) ≤
      K * ∫⁻ x, W x ∂μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have htrans : (μ.transpose B).variation = μ.variation := by
    exact VectorMeasure.variation_transpose_eq μ B (by intro a b; simp [B, nnnorm_mul])
  have hm := VectorMeasure.variation_map_le (μ := μ.withDensity D B) (φ := π)
  calc
    _ ≤ ∫⁻ y, w y ∂((μ.withDensity D B).variation.map π) := lintegral_mono' hm le_rfl
    _ = ∫⁻ x, w (π x) ∂(μ.withDensity D B).variation := lintegral_map hw hπ
    _ = ∫⁻ x, w (π x) ∂(μ.variation.withDensity fun x => ‖D x‖ₑ) := by
      rw [VectorMeasure.variation_withDensity hD (by intro a b; simp [B, nnnorm_mul]), htrans]
    _ = ∫⁻ x, ‖D x‖ₑ * w (π x) ∂μ.variation :=
      lintegral_withDensity_eq_lintegral_mul₀ hD.aestronglyMeasurable.enorm
        (hw.comp hπ).aemeasurable
    _ ≤ _ := by
      rw [← lintegral_const_mul K hWm]
      exact lintegral_mono (fun x => mul_le_mul' (hK x) (hW x))

/-- The residual BBF determinant costs one Gram constant per
residual contraction. Occurrences may coincide at any configuration,
and the coefficient measure may charge their coincidence sets. -/
theorem referenceUV_bbfResidual_weightedVariation
    {X Y L M H E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (μ : VectorMeasure X ℂ) (R : ℝ) (hR : 0 ≤ R)
    (A : L → H) (B : M → H) (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ l, ‖B l‖ ≤ R)
    (r : X → Fin n → L) (c : X → Fin n → M)
    (u v : Fin n → E) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (D : X → ℂ) (hD : μ.Integrable D)
    (hdet : ∀ x, D x = (Matrix.of fun i j =>
      ⟪u i, v j⟫_ℂ * ⟪A (r x i), B (c x j)⟫_ℂ).det)
    (π : X → Y) (hπ : Measurable π)
    (w : Y → ℝ≥0∞) (W : X → ℝ≥0∞) (hw : Measurable w) (hWm : Measurable W)
    (hW : ∀ x, w (π x) ≤ W x) :
    (∫⁻ y, w y ∂((μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map π).variation) ≤
      ENNReal.ofReal ((R^2)^n) * ∫⁻ x, W x ∂μ.variation := by
  apply referenceUV_projectWeightedVariation_of_bound μ D hD π hπ w W hw hWm hW
  intro x
  rw [← ofReal_norm, hdet x]
  apply ENNReal.ofReal_le_ofReal
  simpa using jetKernelOneStep_interpolated_det_bound 1 R (fun _ => 0) (fun _ => 0)
    A B (by norm_num) hR (by simpa using hA) (by simpa using hB) (r x) (c x) u v hu hv

/-- The anchored coefficient of a spanning tree in a rooted vertex
order. The chart at step n restores the new child's positions in the
current root coordinates using the n-th edge displacement. -/
@[expose] noncomputable def referenceUV_treeCoefficients
    {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μ : ℕ → VectorMeasure X ℂ) (m : Measure G) (C : ℕ → G → ℂ)
    (restore : ℕ → X × X × G → X) : ℕ → VectorMeasure X ℂ
  | 0 => μ 0
  | n+1 => referenceUV_joinCoefficients (referenceUV_treeCoefficients μ m C restore n)
      (μ (n+1)) m (C n) (restore n)

/-- The continuum spatial part of a BBF tree term. At each attachment,
the union weight is bounded by the current cluster, the new cluster,
and the connecting edge weights. The complete estimate pays each
child measure and each edge exactly once. -/
theorem referenceUV_treeCoefficients_weightedVariation
    {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μ : ℕ → VectorMeasure X ℂ) (m : Measure G) (C : ℕ → G → ℂ)
    (hμ : ∀ i, IsFiniteMeasure (μ i).variation) (hC : ∀ i, Integrable (C i) m)
    (restore : ℕ → X × X × G → X) (hr : ∀ i, Measurable (restore i))
    (wx W : ℕ → X → ℝ≥0∞) (wG : ℕ → G → ℝ≥0∞)
    (hx : ∀ i, Measurable (wx i)) (hW : ∀ i, Measurable (W i))
    (hG : ∀ i, Measurable (wG i)) (hinit : W 0 = wx 0)
    (hweight : ∀ (i : ℕ) (p : X × X × G),
      W (i+1) (restore i p) ≤ W i p.1 * (wx (i+1) p.2.1 * wG i p.2.2))
    (n : ℕ) :
    IsFiniteMeasure (referenceUV_treeCoefficients μ m C restore n).variation ∧
    (∫⁻ z, W n z ∂(referenceUV_treeCoefficients μ m C restore n).variation) ≤
      (∏ i ∈ Finset.range (n+1), ∫⁻ x, wx i x ∂(μ i).variation) *
        (∏ i ∈ Finset.range n, ∫⁻ d, wG i d * ‖C i d‖ₑ ∂m) := by
  induction n with
  | zero => simpa [referenceUV_treeCoefficients, hinit] using hμ 0
  | succ n ih =>
    obtain ⟨hfin, hprev⟩ := ih
    have := hμ (n+1)
    simp only [referenceUV_treeCoefficients, Finset.prod_range_succ]
    refine ⟨referenceUV_joinCoefficients_finite _ _ m _ (hC n) _, ?_⟩
    apply (referenceUV_joinCoefficients_weightedVariation _ _ m _ (hC n) _ (hr n)
      (W n) (wx (n+1)) (wG n) (W (n+1)) (hW n) (hx (n+1)) (hG n)
      (hW (n+1)) (hweight n)).trans
    simp only [Finset.prod_range_succ] at hprev
    refine (mul_le_mul' (mul_le_mul' hprev le_rfl) le_rfl).trans_eq ?_
    ac_rfl

end TiltedIsing.Impl.RG
