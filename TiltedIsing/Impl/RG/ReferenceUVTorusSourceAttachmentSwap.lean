-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceAttachmentPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarProduct
import Mathlib.Tactic

/-! # Reversing the ordered fermion–scalar product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem mixedProduct_finite
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hC : Integrable (fun x => v (referenceUV_toSquareTorus L (-x)))
      (volume.restrict (Metric.closedBall 0 (L/2)))) :
    IsFiniteMeasure (referenceUV_torusSourceProductPinned L v j μ ν).variation := by
  let U := referenceUV_torusSourceProductOnChart L v j μ ν
  have : IsFiniteMeasure U.variation := referenceUV_joinCoefficients_finite μ ν _ _ hC
    (referenceUV_restoreSourceProduct j)
  exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j U)

private theorem reverse_edge_integrals
    {X Y Z G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    (ρ' : VectorMeasure Z ℂ) (ρ : VectorMeasure G ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    [IsFiniteMeasure ρ'.variation] [IsFiniteMeasure ρ.variation]
    (Q : Z → G) (hQ : Measurable Q) (d : Y → G) (hd : Measurable d)
    (F : X × G → ℂ) (hF : Measurable F) (hFb : ∀ z, ‖F z‖ ≤ 1)
    (hρ : ρ'.map Q = ρ) (hρne : ρ.map Neg.neg = ρ) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, (∫ᵛ x, (∫ᵛ a, F (x,d y-Q a) ∂[B; ρ']) ∂[B; μ]) ∂[B; ν]) =
    ∫ᵛ x, (∫ᵛ y, (∫ᵛ a, F (x,d y+Q a) ∂[B; ρ']) ∂[B; ν]) ∂[B; μ] := by
  intro B
  let J (p : X × Y) := ∫ᵛ a, F (p.1,d p.2+a) ∂[B; ρ]
  have hJm : Measurable J := by
    have he : Measurable (fun q : (X × Y) × G => F (q.1.1,d q.1.2+q.2)) :=
      hF.comp (measurable_fst.fst.prodMk ((hd.comp measurable_fst.snd).add measurable_snd))
    exact (he.stronglyMeasurable.integral_vectorMeasure_prod_right' (B := B) (ν := ρ)).measurable
  have hJb (p : X × Y) : ‖J p‖ ≤ 1 * ‖B‖ * ρ.variation.real Set.univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const (μ := ρ) (B := B)
      (f := fun a => F (p.1, d p.2 + a)) (Filter.Eventually.of_forall fun a => hFb _)
  have hJi : Integrable J (μ.variation.prod ν.variation) :=
    Integrable.of_bound (μ := μ.variation.prod ν.variation) (f := J)
      hJm.aestronglyMeasurable _ (Filter.Eventually.of_forall hJb)
  have hplus (x : X) (y : Y) : (∫ᵛ a, F (x,d y+Q a) ∂[B; ρ']) = J (x,y) := by
    let t (z : G) := F (x,d y+z)
    have ht : Measurable t := hF.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    have hi : ρ'.Integrable (t ∘ Q) :=
      Integrable.of_bound (ht.comp hQ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun a => hFb (x,d y+Q a))
    change (∫ᵛ a, t (Q a) ∂[B; ρ']) = _
    rw [← VectorMeasure.integral_map hQ ht.aestronglyMeasurable hi, hρ]
  have hminus (x : X) (y : Y) : (∫ᵛ a, F (x,d y-Q a) ∂[B; ρ']) = J (x,y) := by
    let t (z : G) := F (x,d y+z)
    have ht : Measurable t := hF.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    have hi (m₀ : VectorMeasure G ℂ) [IsFiniteMeasure m₀.variation] :
        m₀.Integrable (t ∘ Neg.neg) := Integrable.of_bound
      (ht.comp measurable_neg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => hFb (x,d y+(-a)))
    have hj : ρ'.Integrable ((t ∘ Neg.neg) ∘ Q) :=
      Integrable.of_bound ((ht.comp measurable_neg).comp hQ).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun a => hFb (x,d y+(-Q a)))
    change (∫ᵛ a, F (x,d y-Q a) ∂[B; ρ']) = _
    simp only [sub_eq_add_neg]
    change (∫ᵛ a, (t ∘ Neg.neg) (Q a) ∂[B; ρ']) = _
    rw [← VectorMeasure.integral_map hQ (ht.comp measurable_neg).aestronglyMeasurable hj, hρ]
    change (∫ᵛ a, t (-a) ∂[B; ρ]) = _
    rw [← VectorMeasure.integral_map measurable_neg ht.aestronglyMeasurable (hi ρ), hρne]
  simp_rw [hplus, hminus]
  have hp' := VectorMeasure.integral_prod (μ := μ) (ν := ν) (A := B) (D := B) (B := B) (C := B) hJi
    (by intro a b c; simp only [B, ContinuousLinearMap.mul_apply']; ring)
  have hm' := VectorMeasure.integral_prod_symm (μ := μ) (ν := ν) (A := B) (D := B) (B := B) (C := B) hJi
    (by intro a b c; simp only [B, ContinuousLinearMap.mul_apply']; ring)
  exact hm'.symm.trans hp'

set_option backward.isDefEq.respectTransparency false in
/-- Reversing the mixed source product changes the edge direction.
For an even potential the two ordered position integrals give the
same quadratic measure in every surviving fermion frame. -/
theorem referenceUV_torusSourceProduct_scalarLeft_eq_right
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z) (j : Fin 2)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) L v (.inl j) ν μ =
      referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j) μ ν := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
  let Y := (Fin 0 ⊕ Fin 2) → ℝ × ℝ
  let Q := referenceUV_toSquareTorus L
  let d (y : Y) := Q (y (.inr 0))
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let C (z : ℝ × ℝ) := v (Q (-z))
  let ρ' := m.withDensityᵥ C
  let ρ := (volume : Measure G).withDensityᵥ v
  let P := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) L v (.inl j) ν μ
  let R := referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j) μ ν
  have hQ : Measurable Q := referenceUV_toSquareTorus_measurable L
  have hd : Measurable d := hQ.comp (measurable_pi_apply (Sum.inr 0 : Fin 0 ⊕ Fin 2))
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hC : Integrable C m :=
    Integrable.of_bound (hv.measurable.comp (hQ.comp measurable_neg)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))
  have : IsFiniteMeasure ρ'.variation := by
    rw [show ρ'.variation = m.withDensity (fun x => ‖C x‖ₑ) from Measure.variation_withDensityᵥ hC]
    exact isFiniteMeasure_withDensity (show (∫⁻ x, ‖C x‖ₑ ∂m) < ⊤ from hC.2).ne
  have hρ : ρ'.map Q = ρ := referenceUV_torusPotentialEdge_map L v hv hev
  have hρne : ρ.map Neg.neg = ρ := referenceUV_torusPotentialDensity_map_neg_eq L v hv hev
  have : IsFiniteMeasure ρ.variation := hρ ▸ inferInstance
  have : IsFiniteMeasure P.variation := mixedProduct_finite (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) L v (.inl j) ν μ hC
  have : IsFiniteMeasure R.variation := mixedProduct_finite (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j) μ ν hC
  change P = R
  refine VectorMeasure.ext (s := P) (t := R) ?_
  intro S hS
  let g : X → ℂ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hb (x) : ‖g x‖ ≤ 1 := by by_cases h : x ∈ S <;> simp [g,h]
  have hp := referenceUV_torusSourceProductPinned_complexPair_of_integrable
    (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) L v (.inl j) ν μ g hg 1 hb hC
  have hr := referenceUV_torusSourceProductPinned_complexPair_of_integrable
    (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j) μ ν g hg 1 hb hC
  have hset (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation] :
      (∫ᵛ x, g x ∂[B; U]) = U S := by
    rw [show g = S.indicator (fun (_ : X) => (1 : ℂ)) from rfl, VectorMeasure.integral_indicator_const _ hS]
    simp only [B, ContinuousLinearMap.mul_apply', one_mul]
    rfl
  have hLeft := (hset P).symm.trans hp
  have hRight := (hset R).symm.trans hr
  let F (z : X × G) := referenceUV_wrappedTest L (.inl j) g (referenceUV_appendScalarSource L z)
  have hF : Measurable F := (referenceUV_wrappedTest_measurable L (.inl j) g hg).comp
    (referenceUV_appendScalarSource_measurable L)
  have hFb (z) : ‖F z‖ ≤ 1 := referenceUV_wrappedTest_norm_le L (.inl j) g 1 hb _
  have hPl : P S =
      ∫ᵛ y, (∫ᵛ x, (∫ᵛ a, F (x,d y-Q a) ∂[B; ρ']) ∂[B; μ]) ∂[B; ν] := by
    refine hLeft.trans ?_
    apply VectorMeasure.integral_congr_ae
    filter_upwards [] with y
    apply VectorMeasure.integral_congr_ae
    filter_upwards [] with x
    apply VectorMeasure.integral_congr_ae
    filter_upwards [] with z
    exact referenceUV_wrappedTest_sourceProduct_scalarLeft L j g y x z
  have hPr : R S =
      ∫ᵛ x, (∫ᵛ y, (∫ᵛ a, F (x,d y+Q a) ∂[B; ρ']) ∂[B; ν]) ∂[B; μ] := by
    refine hRight.trans ?_
    apply VectorMeasure.integral_congr_ae
    filter_upwards [] with x
    apply VectorMeasure.integral_congr_ae
    filter_upwards [] with y
    apply VectorMeasure.integral_congr_ae
    filter_upwards [] with z
    exact referenceUV_wrappedTest_sourceProduct_scalarRight L j g x y z
  have hswap := reverse_edge_integrals (X := X) (Y := Y) (Z := ℝ × ℝ) (G := G)
    μ ν ρ' ρ Q hQ d hd F hF hFb hρ hρne
  exact hPl.trans (hswap.trans hPr.symm)

end TiltedIsing.Impl.RG
