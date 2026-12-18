-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionCumulant
import Mathlib.Tactic

/-! # Pairing complex Fourier tests with a connected contraction

Complex Fourier probes enter the two incoming frames independently.
The retained test is absorbed into the vertex polynomial before the
finite-dimensional Gaussian cumulant is applied.
-/

public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- Real tests can be read inside the complex pairing. -/
theorem referenceUV_pair_ofReal {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (g : X → ℝ) (hg : μ.Integrable g) :
    (∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = ∫ᵛ x, g x ∂•μ := by
  let R := Complex.ofRealCLM
  change (∫ᵛ x, R (g x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [VectorMeasure.integral_continuousLinearMap_comp hg]
  rfl

private theorem weighted_pair_simple {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D) (T : SimpleFunc X ℂ) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ;
      μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)]) =
      ∫ᵛ x, T x * D x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := μ.withDensity D B
  have : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation μ D hD
  have hTD (a : SimpleFunc X ℂ) : μ.Integrable (fun x => a x * D x) := by
    obtain ⟨K, hK⟩ := (a.finite_range.image (fun z => ‖z‖)).bddAbove
    exact hD.bdd_mul (c := K) a.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => hK (Set.mem_image_of_mem _ (Set.mem_range_self x)))
  change (∫ᵛ x, T x ∂[B; η]) = _
  induction T using SimpleFunc.induction with
  | @const c s hs =>
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
    have he : s.piecewise (Function.const X c) (Function.const X 0) =
        s.indicator (fun _ => c) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he, VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.mul_apply',
      show η s = (∫ᵛ x, D x ∂[B; μ.restrict s]) from VectorMeasure.withDensity_apply hD]
    have hmul : (fun x => s.indicator (fun _ => c) x * D x) =
        s.indicator (fun x => c * D x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hmul, VectorMeasure.integral_indicator hs, referenceUV_pair_const_mul _ _ hD.restrict]
  | @add a b _ ha hb =>
    have he : (fun x => (a + b) x * D x) = fun x => a x * D x + b x * D x := by
      funext x
      simp [SimpleFunc.coe_add, add_mul]
    rw [he, VectorMeasure.integral_fun_add (hTD a) (hTD b)]
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    rw [VectorMeasure.integral_fun_add (a.integrable_of_isFiniteMeasure (μ := η.variation))
      (b.integrable_of_isFiniteMeasure (μ := η.variation)), ha, hb]

private theorem weighted_pair {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (g : X → ℂ) (hg : Measurable g) (K : ℝ) (hK : ∀ x, ‖g x‖ ≤ K) :
    (∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)]) =
      ∫ᵛ x, g x * D x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := μ.withDensity D B
  have : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation μ D hD
  let a := SimpleFunc.approxOn g hg (range g ∪ {0}) 0 (by simp)
  have ha (n : ℕ) (x : X) : ‖a n x‖ ≤ K := by
    rcases SimpleFunc.approxOn_mem hg (by simp : (0 : ℂ) ∈ range g ∪ {0}) n x with
      ⟨y, hy⟩ | hz
    · rw [← hy]
      exact hK y
    · rw [Set.mem_singleton_iff.mp hz, norm_zero]
      exact (norm_nonneg (g x)).trans (hK x)
  have hlim (x : X) : Tendsto (fun n => a n x) atTop (𝓝 (g x)) :=
    SimpleFunc.tendsto_approxOn hg (by simp : (0 : ℂ) ∈ range g ∪ {0})
      (subset_closure (Or.inl (Set.mem_range_self x)))
  have hleft : Tendsto (fun n => ∫ᵛ x, a n x ∂[B; η]) atTop
      (𝓝 (∫ᵛ x, g x ∂[B; η])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (a n).measurable.aestronglyMeasurable) (integrable_const K)
      (fun n => Eventually.of_forall (ha n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ᵛ x, a n x * D x ∂[B; μ]) atTop
      (𝓝 (∫ᵛ x, g x * D x ∂[B; μ])) := by
    apply VectorMeasure.tendsto_integral_of_dominated_convergence (fun x => K * ‖D x‖)
    · exact fun n => (a n).measurable.aestronglyMeasurable.mul hD.1
    · exact hD.norm.const_mul K
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ha n x) (norm_nonneg _)
    · filter_upwards with x
      exact (hlim x).mul tendsto_const_nhds
  exact tendsto_nhds_unique hleft
    (hright.congr (fun n => (weighted_pair_simple μ D hD (a n)).symm))

/-- Pull a bounded complex test back through a weighted pushforward
of a finite complex measure. -/
theorem referenceUV_pair_weightedPushforward
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (D : X → ℂ) (hD : μ.Integrable D)
    (keep : X → Y) (hkeep : Measurable keep)
    (g : Y → ℂ) (hg : Measurable g) (K : ℝ) (hK : ∀ y, ‖g y‖ ≤ K) :
    (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
      (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep]) =
      ∫ᵛ x, (g (keep x) * D x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := μ.withDensity D B
  have : IsFiniteMeasure η.variation := referenceUV_withComplexDensity_finiteVariation μ D hD
  have hi : η.Integrable (g ∘ keep) :=
    Integrable.of_bound (hg.comp hkeep).aestronglyMeasurable K
      (Eventually.of_forall fun x => hK (keep x))
  change (∫ᵛ y, g y ∂[B; η.map keep]) = _
  rw [VectorMeasure.integral_map hkeep hg.aestronglyMeasurable hi]
  exact weighted_pair μ D hD (g ∘ keep) (hg.comp hkeep) K (fun x => hK (keep x))

open Grassmann

/-- The complex Fourier version of contraction and pairing on a
common chart. Each incoming complex factor multiplies its own
Grassmann polynomial before applying the cumulant. -/
theorem referenceUV_coefficientProduct_pushforward_complexPair_cumulant
    {r n d : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (v : ∀ i, X i → GaussianExternalAlgebra n d)
    (read : Algebra d →ₗ[ℂ] ℂ) {J : Type*} [Fintype J]
    (b : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    {Z : Type*} [MeasurableSpace Z] (keep : (∀ i, X i) → Z) (hkeep : Measurable keep)
    (g : Z → ℂ) (hg : Measurable g) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K)
    (φ : ∀ i, X i → ℂ) (ht : ∀ x, g (keep x) = ∏ i, φ i (x i))
    (hv : ∀ i j, (μ i).Integrable (fun z => φ i z • b.coord j (v i z))) :
    let τ := referenceUV_coefficientProduct μ
    let D := fun x => read (gaussianCovarianceJointCumulant C (fun i => v i (x i)))
    τ.Integrable D →
    (∫ᵛ z, g z ∂[ContinuousLinearMap.mul ℝ ℂ;
        (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep]) =
      read (gaussianCovarianceJointCumulant C (fun i =>
        ∑ j, (∫ᵛ z, (φ i z • b.coord j (v i z))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b j)) := by
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := Fin r)
  let v' := fun i z => φ i z • v i z
  have hscale (x : ∀ i, X i) :
      g (keep x) * read (gaussianCovarianceJointCumulant C (fun i => v i (x i))) =
        read (gaussianCovarianceJointCumulant C (fun i => v' i (x i))) := by
    rw [← firstSourceCumulantMultilinear_gaussian, ← firstSourceCumulantMultilinear_gaussian]
    change _ = read (F (fun i => φ i (x i) • v i (x i)))
    rw [F.map_smul_univ, map_smul, ← ht, smul_eq_mul]
  have hv' (i : Fin r) (j : J) : (μ i).Integrable (fun z => b.coord j (v' i z)) := by
    simpa only [v', map_smul] using hv i j
  dsimp only
  intro hD
  rw [referenceUV_pair_weightedPushforward _ _ hD keep hkeep g hg K hK]
  simp_rw [hscale]
  simpa only [v', map_smul] using referenceUV_coefficientProduct_pair_cumulant μ C v' read b hv'

end TiltedIsing.Impl.RG
