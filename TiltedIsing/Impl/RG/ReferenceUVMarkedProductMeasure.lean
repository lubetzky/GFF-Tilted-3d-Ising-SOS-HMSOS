-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVMarkedDensityTests
public import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Product of the weighted marked marginals -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- A separated density and the two separate mark projections
commute with the product of the incoming coefficient measures. -/
theorem referenceUV_weightedMarkProduct
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (f : X → U) (g : Y → V) (hf : Measurable f) (hg : Measurable g)
    (a : X → ℂ) (b : Y → ℂ) (ha : μ.Integrable a) (hb : ν.Integrable b) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    ((μ.prod ν B).withDensity (fun p => a p.1 * b p.2) B).map (Prod.map f g) =
      ((μ.withDensity a B).map f).prod ((ν.withDensity b B).map g) B := by
  classical
  intro B
  haveI : IsFiniteMeasure (μ.withDensity a B).variation :=
    referenceUV_withComplexDensity_finiteVariation μ a ha
  haveI : IsFiniteMeasure (ν.withDensity b B).variation :=
    referenceUV_withComplexDensity_finiteVariation ν b hb
  have hab : (μ.prod ν B).Integrable (fun p => a p.1 * b p.2) :=
    (ha.mul_prod hb).prod_vectorMeasure
  symm
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A D hA hD
  rw [VectorMeasure.map_apply _ (hf.prodMap hg) (hA.prod hD),
    VectorMeasure.map_apply _ hf hA, VectorMeasure.map_apply _ hg hD,
    VectorMeasure.withDensity_apply hab, VectorMeasure.withDensity_apply ha,
    VectorMeasure.withDensity_apply hb, ContinuousLinearMap.mul_apply']
  let S := f ⁻¹' A
  let T := g ⁻¹' D
  have hS : MeasurableSet S := hf hA
  have hT : MeasurableSet T := hg hD
  change (∫ᵛ p, a p.1 * b p.2 ∂[B; (μ.prod ν B).restrict (S ×ˢ T)]) =
    (∫ᵛ x, a x ∂[B; μ.restrict S]) * ∫ᵛ y, b y ∂[B; ν.restrict T]
  rw [← VectorMeasure.integral_indicator (hS.prod hT), ← VectorMeasure.integral_indicator hS,
    ← VectorMeasure.integral_indicator hT]
  have he : (S ×ˢ T).indicator (fun p : X × Y => a p.1 * b p.2) =
      fun p => S.indicator a p.1 * T.indicator b p.2 := by
    funext p
    by_cases hp : p.1 ∈ S <;> by_cases hq : p.2 ∈ T <;>
      simp [Set.mem_prod, hp, hq]
  rw [he]
  exact referenceUV_pair_separated μ ν _ _ (ha.indicator hS) (hb.indicator hT)

/-- A single marked coordinate is determined by continuous
`[0,1]`-valued tests. -/
theorem referenceUV_markedMeasure_ext_of_continuousTests
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ ν : VectorMeasure Z ℂ} [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ t : Z → ℝ, Continuous t → (∀ z, 0 ≤ t z ∧ t z ≤ 1) →
      (∫ᵛ z, (t z : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∫ᵛ z, (t z : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :
    μ = ν := by
  let F (z : Z) (_ : Fin 1) := z
  have hF : Measurable F := Measurable.of_eval fun _ => measurable_id
  have hc : μ.map F = ν.map F := by
    apply referenceUV_kernel_ext_of_productTests
    intro φ hc hb
    let t (y : Fin 1 → Z) := φ 0 (y 0)
    have ht : Measurable t := (hc 0).measurable.comp (measurable_pi_apply 0)
    have hd (η : VectorMeasure Z ℂ) [IsFiniteMeasure η.variation] :
        η.Integrable (t ∘ F) := by
      apply Integrable.of_bound (ht.comp hF).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        change ‖φ 0 z‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hb 0 z).1]
        exact (hb 0 z).2
    simp only [Fin.prod_univ_one]
    change (∫ᵛ y, t y ∂•(μ.map F)) = ∫ᵛ y, t y ∂•(ν.map F)
    rw [VectorMeasure.integral_map hF ht.aestronglyMeasurable (hd μ),
      VectorMeasure.integral_map hF ht.aestronglyMeasurable (hd ν)]
    change (∫ᵛ y, (t ∘ F) y ∂•μ) = ∫ᵛ y, (t ∘ F) y ∂•ν
    rw [← referenceUV_pair_ofReal μ (t ∘ F) (hd μ), ← referenceUV_pair_ofReal ν (t ∘ F) (hd ν)]
    exact h (φ 0) (hc 0) (hb 0)
  ext A hA
  let B := (fun y : Fin 1 → Z => y 0) ⁻¹' A
  have hB : MeasurableSet B := measurable_pi_apply 0 hA
  have he := congrArg (fun η : VectorMeasure (Fin 1 → Z) ℂ => η B) hc
  rw [VectorMeasure.map_apply _ hF hB, VectorMeasure.map_apply _ hF hB] at he
  exact he

/-- A finite sum of single-mark pairings gives the corresponding
weighted marginal on the marked point. -/
theorem referenceUV_markedMeasure_eq_density_of_tests
    {X Z A : Type*} [MeasurableSpace X] [Fintype A]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : A → VectorMeasure X ℂ) [∀ a, IsFiniteMeasure (μ a).variation]
    (p : X → Z) (hp : Measurable p) (g : A → X → ℂ)
    (hg : ∀ a, (μ a).Integrable (g a))
    (m : Measure Z) (F : Z → ℂ) (hF : Integrable F m)
    (h : ∀ t : Z → ℝ, Continuous t → (∀ z, 0 ≤ t z ∧ t z ≤ 1) →
      (∑ a, ∫ᵛ x, (t (p x) : ℂ) * g a x ∂[ContinuousLinearMap.mul ℝ ℂ; μ a]) =
        ∫ y, (t y : ℂ) * F y ∂m) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∑ a, ((μ a).withDensity (g a) B).map p) = m.withDensityᵥ F := by
  classical
  intro B
  let W (a : A) := ((μ a).withDensity (g a) B).map p
  haveI (a : A) : IsFiniteMeasure (W a).variation := by
    have := referenceUV_withComplexDensity_finiteVariation (μ a) (g a) (hg a)
    unfold W
    infer_instance
  haveI : IsFiniteMeasure (∑ a, W a).variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ W)
  haveI : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hF.2
  change (∑ a, W a) = _
  apply referenceUV_markedMeasure_ext_of_continuousTests
  intro t ht hb
  let ψ (y : Z) := (t y : ℂ)
  have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp ht.measurable
  have hψb (y : Z) : ‖ψ y‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    exact (hb y).2
  have hInt (a : A) : (W a).Integrable ψ :=
    Integrable.of_bound hψ.aestronglyMeasurable 1 (Filter.Eventually.of_forall hψb)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun a _ => hInt a),
    referenceUV_pair_withDensityᵥ m F hF ψ hψ 1 hψb]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h t ht hb)
  exact referenceUV_pair_weightedPushforward (μ a) (g a) (hg a) p hp ψ hψ 1 hψb

set_option backward.isDefEq.respectTransparency false in
/-- Pairing two marked marginals against a joint potential can be
done either on the two incoming coefficient measures or directly on
the two point densities read from those measures. -/
theorem referenceUV_pair_markedProduct_of_marginals
    {X Y U V A D : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] [Fintype A] [Fintype D]
    (μ : A → VectorMeasure X ℂ) (ν : D → VectorMeasure Y ℂ)
    [∀ a, IsFiniteMeasure (μ a).variation] [∀ b, IsFiniteMeasure (ν b).variation]
    (p : X → U) (q : Y → V) (hp : Measurable p) (hq : Measurable q)
    (f : A → X → ℂ) (g : D → Y → ℂ)
    (hf : ∀ a, (μ a).Integrable (f a)) (hg : ∀ b, (ν b).Integrable (g b))
    (m : Measure U) (n : Measure V) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (F : U → ℂ) (G : V → ℂ) (hF : Integrable F m) (hG : Integrable G n)
    (v : U × V → ℂ) (hv : Measurable v) (K : ℝ) (hK : ∀ z, ‖v z‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∑ a, ((μ a).withDensity (f a) B).map p) = m.withDensityᵥ F →
    (∑ b, ((ν b).withDensity (g b) B).map q) = n.withDensityᵥ G →
    (∑ a, ∑ b, ∫ᵛ z, v (p z.1, q z.2) * (f a z.1 * g b z.2) ∂[B; (μ a).prod (ν b) B]) =
      ∫ z, v z * (F z.1 * G z.2) ∂(m.prod n) := by
  classical
  intro B hμ hν
  let W (a : A) := ((μ a).withDensity (f a) B).map p
  let Z (b : D) := ((ν b).withDensity (g b) B).map q
  haveI (a : A) : IsFiniteMeasure (W a).variation := by
    have := referenceUV_withComplexDensity_finiteVariation (μ a) (f a) (hf a)
    unfold W
    infer_instance
  haveI (b : D) : IsFiniteMeasure (Z b).variation := by
    have := referenceUV_withComplexDensity_finiteVariation (ν b) (g b) (hg b)
    unfold Z
    infer_instance
  haveI : IsFiniteMeasure (∑ a, W a).variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ W)
  haveI : IsFiniteMeasure (∑ b, Z b).variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le Finset.univ Z)
  have hprod : (∑ a, W a).prod (∑ b, Z b) B = ∑ a, ∑ b, (W a).prod (Z b) B := by
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro E H hE hH
    simp only [FunLike.coe_sum, Finset.sum_apply, VectorMeasure.prod_apply, B, ContinuousLinearMap.mul_apply',
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hrep : (∑ a, W a).prod (∑ b, Z b) B =
      (m.prod n).withDensityᵥ (fun z => F z.1 * G z.2) := by
    change (∑ a, W a) = _ at hμ
    change (∑ b, Z b) = _ at hν
    rw [hμ, hν, referenceUV_coefficientProduct_of_densities m n F G hF hG]
  have hpair (a : A) (b : D) : (∫ᵛ z, v (p z.1, q z.2) * (f a z.1 * g b z.2)
      ∂[B; (μ a).prod (ν b) B]) = ∫ᵛ z, v z ∂[B; (W a).prod (Z b) B] := by
    have hi : ((μ a).prod (ν b) B).Integrable (fun z => f a z.1 * g b z.2) :=
      ((hf a).mul_prod (hg b)).prod_vectorMeasure
    have H := referenceUV_pair_weightedPushforward _ _ hi (Prod.map p q) (hp.prodMap hq)
      v hv K hK
    rw [referenceUV_weightedMarkProduct (μ a) (ν b) p q hp hq (f a) (g b) (hf a) (hg b)] at H
    exact H.symm
  simp_rw [hpair]
  have hi (a : A) (b : D) : ((W a).prod (Z b) B).Integrable v :=
    Integrable.of_bound hv.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  have H : (∫ᵛ z, v z ∂[B; ∑ a, ∑ b, (W a).prod (Z b) B]) =
      ∑ a, ∑ b, ∫ᵛ z, v z ∂[B; (W a).prod (Z b) B] := by
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun a _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun b _ => hi a b))]
    exact Finset.sum_congr rfl fun a _ =>
      VectorMeasure.integral_finsetSum_vectorMeasure (fun b _ => hi a b)
  rw [← H, ← hprod, hrep, referenceUV_pair_withDensityᵥ _ _ (hF.mul_prod hG) v hv K hK]

end TiltedIsing.Impl.RG
