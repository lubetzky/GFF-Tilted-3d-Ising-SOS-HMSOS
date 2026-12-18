-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceAttachmentGeometry
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductConvolution
import Mathlib.Tactic

/-! # Pairing an attached, already smoothed source -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Integrate one scalar displacement against the marked fermion tuple
and center the result on the signed chart. -/
@[expose] noncomputable def referenceUV_torusAttachScalarSource
    (L : ℝ) [Fact (0 < L)] (j : Fin 2)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (Y : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
    VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ :=
  referenceUV_wrappedCoefficientReanchor L (.inl j)
    ((μ.prod Y (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_appendScalarSource L))

/-- The attached-source measure uses the corrected test integrated
against the input fermion and scalar measures. -/
theorem referenceUV_torusAttachScalarSource_pair
    (L : ℝ) [Fact (0 < L)] (j : Fin 2)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (Y : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure Y.variation]
    (g : ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) → ℂ) (hg : Measurable g) (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let F := referenceUV_wrappedTest L (.inl j) g ∘ referenceUV_appendScalarSource L
    (∫ᵛ x, g x ∂[B; referenceUV_torusAttachScalarSource L j μ Y]) =
      ∫ᵛ x, (∫ᵛ y, F (x,y) ∂[B; Y]) ∂[B; μ] := by
  intro B F
  let A := referenceUV_appendScalarSource (f := 2) L
  let gp := referenceUV_wrappedTest L (.inl j) g
  let P := μ.prod Y B
  have hA : Measurable A := referenceUV_appendScalarSource_measurable L
  have hgp : Measurable gp := referenceUV_wrappedTest_measurable L (.inl j) g hg
  have hF : Measurable F := hgp.comp hA
  have hb (z) : ‖F z‖ ≤ K := referenceUV_wrappedTest_norm_le L (.inl j) g K hK (A z)
  have hP : P.variation ≤ μ.variation.prod Y.variation := by
    simpa only [B, ContinuousLinearMap.opENorm_mul, one_smul] using
      (VectorMeasure.variation_prod_le (μ := μ) (ν := Y) (B := B))
  have hI : Integrable F (μ.variation.prod Y.variation) :=
    Integrable.of_bound hF.aestronglyMeasurable K (Filter.Eventually.of_forall hb)
  unfold referenceUV_torusAttachScalarSource
  rw [referenceUV_wrappedCoefficientReanchor_complexPair L (.inl j) _ g hg K hK]
  change (∫ᵛ z, gp z ∂[B; P.map A]) = _
  rw [VectorMeasure.integral_map hA hgp.aestronglyMeasurable (hI.mono_measure hP)]
  exact VectorMeasure.integral_prod hI (fun a b c => by simp only [B, ContinuousLinearMap.mul_apply']; ring)

set_option backward.isDefEq.respectTransparency false in
/-- Integrate the signed scalar factor and its potential edge before
taking the variation of a quadratic kernel with one surviving source. -/
theorem referenceUV_torusSourceProduct_scalarRight_eq_attach
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z) (j : Fin 2)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    let Q := referenceUV_toSquareTorus L
    let ρ := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v
    referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      L v (.inl j) μ ν =
      referenceUV_torusAttachScalarSource L j μ
        (referenceUV_torusScalarConvolution L (ν.map (fun y => Q (y (.inr 0)))) ρ) := by
  intro Q ρ
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
  let Y := (Fin 0 ⊕ Fin 2) → ℝ × ℝ
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let C (d : ℝ × ℝ) := v (Q (-d))
  let ρ' := m.withDensityᵥ C
  let d (y : Y) := Q (y (.inr 0))
  let N := ν.map d
  let ω := referenceUV_torusScalarConvolution L N ρ
  let P := referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
    L v (.inl j) μ ν
  let Z := referenceUV_torusAttachScalarSource L j μ ω
  have hQ : Measurable Q := referenceUV_toSquareTorus_measurable L
  have hd : Measurable d := hQ.comp (measurable_pi_apply (Sum.inr 0 : Fin 0 ⊕ Fin 2))
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hC : Integrable C m := Integrable.of_bound
    (hv.measurable.comp (hQ.comp measurable_neg)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))
  have : IsFiniteMeasure ρ'.variation := by
    rw [show ρ'.variation = m.withDensity (fun x => ‖C x‖ₑ) from Measure.variation_withDensityᵥ hC]
    exact isFiniteMeasure_withDensity (show (∫⁻ x, ‖C x‖ₑ ∂m) < ⊤ from hC.2).ne
  have hρ : ρ'.map Q = ρ := referenceUV_torusPotentialEdge_map L v hv hev
  have : IsFiniteMeasure ρ.variation := hρ ▸ inferInstance
  have : IsFiniteMeasure ω.variation := referenceUV_torusScalarConvolution_finiteVariation L N ρ
  have hf : IsFiniteMeasure P.variation := by
    let U := referenceUV_torusSourceProductOnChart (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      L v (.inl j) μ ν
    have : IsFiniteMeasure U.variation := referenceUV_joinCoefficients_finite μ ν m C hC
      (referenceUV_restoreSourceProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) (.inl j))
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (.inl j) U)
  have hz : IsFiniteMeasure Z.variation := by
    let V := (μ.prod ω B).map (referenceUV_appendScalarSource (f := 2) L)
    have : IsFiniteMeasure V.variation := by unfold V; infer_instance
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (.inl j) V)
  change P = Z
  ext S hS
  let g : X → ℂ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hb (x) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hp := referenceUV_torusSourceProductPinned_complexPair_of_integrable
    (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j) μ ν g hg 1 hb hC
  have he := referenceUV_torusAttachScalarSource_pair L j μ ω g hg 1 hb
  have hset (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation] :
      (∫ᵛ x, g x ∂[B; U]) = U S := by
    rw [show g = S.indicator (fun (_ : X) => (1 : ℂ)) from rfl,
      VectorMeasure.integral_indicator_const _ hS]
    simp only [B, ContinuousLinearMap.mul_apply', one_mul]
    rfl
  rw [← hset P, ← hset Z, hp, he]
  let F (z : X × G) := referenceUV_wrappedTest L (.inl j) g (referenceUV_appendScalarSource L z)
  have hF : Measurable F := (referenceUV_wrappedTest_measurable L (.inl j) g hg).comp
    (referenceUV_appendScalarSource_measurable L)
  have hfB (z) : ‖F z‖ ≤ 1 := referenceUV_wrappedTest_norm_le L (.inl j) g 1 hb _
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  let f (z : G) := F (x,z)
  have hfm : Measurable f := hF.comp (measurable_const.prodMk measurable_id)
  have hfb (z) : ‖f z‖ ≤ 1 := hfB (x,z)
  change (∫ᵛ y, (∫ᵛ a, referenceUV_wrappedTest L (.inl j) g
    (referenceUV_restoreSourceProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) (.inl j) (x,y,a))
    ∂[B; ρ']) ∂[B; ν]) = ∫ᵛ z, f z ∂[B; ω]
  simp_rw [referenceUV_wrappedTest_sourceProduct_scalarRight]
  change (∫ᵛ y, (∫ᵛ a, f (d y + Q a) ∂[B; ρ']) ∂[B; ν]) = _
  let J (z : G) := ∫ᵛ a, f (z+a) ∂[B; ρ]
  have hJm : Measurable J := by
    have he : Measurable (fun z : G × G => f (z.1+z.2)) :=
      hfm.comp (measurable_fst.add measurable_snd)
    exact (he.stronglyMeasurable.integral_vectorMeasure_prod_right' (B := B) (ν := ρ)).measurable
  have hJb (z) : ‖J z‖ ≤ 1 * ‖B‖ * ρ.variation.real Set.univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a => hfb (z+a))
  have h_inner (y : Y) : (∫ᵛ a, f (d y+Q a) ∂[B; ρ']) = J (d y) := by
    let t (z : G) := f (d y+z)
    have ht : Measurable t := hfm.comp (measurable_const.add measurable_id)
    have hi : ρ'.Integrable (t ∘ Q) :=
      Integrable.of_bound (ht.comp hQ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun a => hfb (d y+Q a))
    change (∫ᵛ a, t (Q a) ∂[B; ρ']) = _
    rw [← VectorMeasure.integral_map hQ ht.aestronglyMeasurable hi, hρ]
  simp_rw [h_inner]
  have hJ : ν.Integrable (J ∘ d) := Integrable.of_bound (hJm.comp hd).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun y => hJb (d y))
  rw [← VectorMeasure.integral_map hd hJm.aestronglyMeasurable hJ]
  exact (referenceUV_torusScalarConvolution_pair L N ρ f hfm 1 hfb).symm

end TiltedIsing.Impl.RG
