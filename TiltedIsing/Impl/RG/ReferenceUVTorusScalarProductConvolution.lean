-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDisplacement
public import TiltedIsing.Impl.RG.ReferenceUVTorusProductReanchor
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.Tactic

/-! # The pinned scalar source product on the displacement torus -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

/-- Compose two measurable pushforwards of a complex measure. -/
theorem referenceUV_vectorMeasure_map_comp {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (f : X → Y) (g : Y → Z)
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext S hS
  rw [VectorMeasure.map_apply _ hg hS, VectorMeasure.map_apply _ hf (hg hS),
    VectorMeasure.map_apply _ (hg.comp hf) hS]
  rfl

/-- Two maps that agree almost everywhere for the variation yield
the same pushforward of the signed measure. -/
theorem referenceUV_vectorMeasure_map_eq_of_ae
    {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (f g : X → G)
    (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[μ.variation] g) :
    μ.map f = μ.map g := by
  ext S hS
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F := S.indicator (fun _ : G => (1 : ℂ))
  have hF : Measurable F := measurable_const.indicator hS
  have hp (a : X → G) (ha : Measurable a) :
      (μ.map a) S = ∫ᵛ x, F (a x) ∂[B; μ] := by
    have hi : μ.Integrable (F ∘ a) := Integrable.of_bound
      (hF.comp ha).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by by_cases hp : a p ∈ S <;> simp [F,hp])
    rw [← VectorMeasure.integral_map ha hF.aestronglyMeasurable hi, VectorMeasure.integral_indicator_const _ hS]
    simp only [B, ContinuousLinearMap.mul_apply', one_mul]
  rw [hp f hf, hp g hg]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [he] with p hp
  exact congrArg F hp

private theorem vectorMeasure_prod_map_map
    {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (f : X → Z) (g : Y → T) (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).prod (ν.map g) (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map (Prod.map f g) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro S U hS hU
  rw [VectorMeasure.map_apply _ (hf.prodMap hg) (hS.prod hU)]
  change μ.prod ν (ContinuousLinearMap.mul ℝ ℂ) ((f ⁻¹' S) ×ˢ (g ⁻¹' U)) = _
  rw [VectorMeasure.prod_apply, VectorMeasure.map_apply _ hf hS, VectorMeasure.map_apply _ hg hU]

/-- The coordinate quotient sends the lifted displacement potential to its Haar density. -/
theorem referenceUV_torusPotentialEdge_map
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (m.withDensityᵥ (fun x => v (referenceUV_toSquareTorus L (-x)))).map
      (referenceUV_toSquareTorus L) = volume.withDensityᵥ v := by
  intro m
  let Q := referenceUV_toSquareTorus L
  have hm : MeasurePreserving Q m volume := referenceUV_squareCell_measurePreserving L
  have hi : Integrable v volume := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV (x : ℝ × ℝ) : v (Q (-x)) = (v ∘ Q) x := by
    change v (-Q x) = v (Q x)
    exact hev (Q x)
  change (m.withDensityᵥ (fun x => v (Q (-x)))).map Q = volume.withDensityᵥ v
  rw [funext hV]
  ext S hS
  rw [VectorMeasure.map_apply _ hm.measurable hS,
    withDensityᵥ_apply (hm.integrable_comp_of_integrable hi) (hm.measurable hS),
    withDensityᵥ_apply hi hS, ← hm.map_eq, Measure.restrict_map hm.measurable hS]
  exact (integral_map hm.measurable.aemeasurable hv.measurable.aestronglyMeasurable).symm

private theorem scalarDisplacement_sourceProduct (L : ℝ)
    (j : Fin 0 ⊕ Fin 2)
    (p : ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) × ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) × (ℝ × ℝ))
    (hp : p.1 (.inr 1) = 0) (hq : p.2.1 (.inr 1) = 0) :
    referenceUV_torusScalarDisplacement L
      (referenceUV_restoreSourceProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) j p) =
      referenceUV_torusScalarDisplacement L p.1 +
        (-referenceUV_torusScalarDisplacement L p.2.1 + referenceUV_toSquareTorus L p.2.2) := by
  let Q := referenceUV_toSquareTorus L
  let x (i : Fin 0 ⊕ Fin 2) := Sum.elim (Fin.elim0 : Fin 0 → ℝ × ℝ)
    (Fin.addCases (fun k : Fin 1 => p.1 (.inr (Fin.castAdd 1 k)))
      (fun k : Fin 1 => p.2.1 (.inr (Fin.castAdd 1 k)) + p.2.2)) i
  have h₀ : x (.inr 0) = p.1 (.inr 0) := by
    change x (.inr (Fin.castAdd 1 (0 : Fin 1))) = _
    simp only [x, Sum.elim_inr, Fin.addCases_left]
    rfl
  have h₁ : x (.inr 1) = p.2.1 (.inr 0)+p.2.2 := by
    change x (.inr (Fin.natAdd 1 (0 : Fin 1))) = _
    simp only [x, Sum.elim_inr, Fin.addCases_right]
    rfl
  have hh : referenceUV_restoreSourceProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) j p =
      referenceUV_reanchor j x := by
    unfold referenceUV_restoreSourceProduct x
    congr 1
    funext i
    rcases i with i | i
    · exact Fin.elim0 i
    · rfl
  rw [hh]
  unfold referenceUV_torusScalarDisplacement referenceUV_reanchor
  change Q ((x (.inr 1)-x j)-(x (.inr 0)-x j)) = _
  rw [h₀, h₁]
  change Q ((p.2.1 (.inr 0)+p.2.2-x j)-(p.1 (.inr 0)-x j)) =
    Q (p.1 (.inr 1)-p.1 (.inr 0)) + (-Q (p.2.1 (.inr 1)-p.2.1 (.inr 0)) + Q p.2.2)
  rw [hp, hq]
  change (Q (p.2.1 (.inr 0)) + Q p.2.2 - Q (x j)) - (Q (p.1 (.inr 0)) - Q (x j)) =
    (Q 0 - Q (p.1 (.inr 0))) + (-(Q 0 - Q (p.2.1 (.inr 0))) + Q p.2.2)
  abel

set_option backward.isDefEq.respectTransparency false in
/-- The scalar source product is exactly convolution of the two
marked displacements with the potential. The displacement for the
second input is reversed by the ordered product. -/
theorem referenceUV_torusScalarSourceProduct_map_displacement
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let B := ContinuousLinearMap.mul ℝ ℂ
    let D := referenceUV_torusScalarDisplacement L
    (referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j μ ν).map D =
      ((μ.map D).prod ((ν.map (fun x => -D x)).prod ρ B) B).map
        (fun p => p.1 + (p.2.1+p.2.2)) := by
  intro ρ B D
  let X := (Fin 0 ⊕ Fin 2) → ℝ × ℝ
  let G := ReferenceUVSquareTorus L
  let Q := referenceUV_toSquareTorus L
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let ρ' := m.withDensityᵥ (fun x => v (Q (-x)))
  let σ := μ.prod (ν.prod ρ' B) B
  let P := referenceUV_restoreSourceProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) j
  let A (z : G × G × G) := z.1 + (z.2.1+z.2.2)
  let E (z : X × X × (ℝ × ℝ)) := (D z.1, -D z.2.1, Q z.2.2)
  have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
  have hQ : Measurable Q := referenceUV_toSquareTorus_measurable L
  have hA : Measurable A := measurable_fst.add (measurable_snd.fst.add measurable_snd.snd)
  have hE : Measurable E := hD.prodMap (hD.neg.prodMap hQ)
  have hP : Measurable P :=
    referenceUV_restoreSourceProduct_measurable (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) j
  have Hρ : ρ'.map Q = ρ := referenceUV_torusPotentialEdge_map L v hv hev
  have hV : Integrable v (volume : Measure G) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV' : Integrable (fun x => v (Q (-x))) m := by
    have h : (fun x => v (Q (-x))) = v ∘ Q := by
      funext x
      change v (-Q x) = v (Q x)
      exact hev (Q x)
    rw [h]
    exact (referenceUV_squareCell_measurePreserving L).integrable_comp_of_integrable hV
  have : IsFiniteMeasure ρ'.variation := by
    rw [show ρ'.variation = m.withDensity (fun x => ‖v (Q (-x))‖ₑ) from Measure.variation_withDensityᵥ hV']
    apply isFiniteMeasure_withDensity
    exact (show (∫⁻ x, ‖v (Q (-x))‖ₑ ∂m) < ⊤ from hV'.2).ne
  have hσ : σ.variation ≤ μ.variation.prod (ν.variation.prod ρ'.variation) := by
    have hP₀ : (ν.prod ρ' B).variation ≤ ν.variation.prod ρ'.variation := by
      simpa only [B, ContinuousLinearMap.opENorm_mul, one_smul] using
        (VectorMeasure.variation_prod_le (μ := ν) (ν := ρ') (B := B))
    have hP₁ : σ.variation ≤ μ.variation.prod (ν.prod ρ' B).variation := by
      simpa only [σ, B, ContinuousLinearMap.opENorm_mul, one_smul] using
        (VectorMeasure.variation_prod_le (μ := μ) (ν := ν.prod ρ' B) (B := B))
    exact hP₁.trans (Measure.prod_mono le_rfl hP₀)
  have hpins : ∀ᵐ p : X × X × (ℝ × ℝ) ∂σ.variation,
      p.1 (.inr 1) = 0 ∧ p.2.1 (.inr 1) = 0 := by
    apply ae_mono hσ
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton _)).inter
        (((measurable_pi_apply _).comp measurable_snd.fst) (measurableSet_singleton _))
    · filter_upwards [hμ] with x hx
      refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
      · have H : MeasurableSet {p : X × (ℝ × ℝ) | p.1 (.inr 1) = 0} :=
          (((measurable_pi_apply (Sum.inr (1 : Fin 2))).comp
            (measurable_fst : Measurable (Prod.fst : X × (ℝ × ℝ) → X)))
            (measurableSet_singleton (0 : ℝ × ℝ)))
        simpa only [hx, true_and] using H
      · filter_upwards [hν] with y hy
        exact Filter.Eventually.of_forall fun _ => ⟨hx,hy⟩
  have hmap : σ.map E = (μ.map D).prod ((ν.map (fun x => -D x)).prod ρ B) B := by
    let R (x : X) := -D x
    have hR : Measurable R := hD.neg
    have hinner := vectorMeasure_prod_map_map ν ρ' R Q hR hQ
    have houter := vectorMeasure_prod_map_map μ (ν.prod ρ' B) D (Prod.map R Q) hD (hR.prodMap hQ)
    change (μ.map D).prod ((ν.prod ρ' B).map (Prod.map R Q)) B = σ.map E at houter
    change (ν.map R).prod (ρ'.map Q) B = (ν.prod ρ' B).map (Prod.map R Q) at hinner
    rw [← houter, ← hinner, Hρ]
  rw [referenceUV_torusSourceProductPinned, referenceUV_torusScalarDisplacement_map_reanchor]
  change (σ.map P).map D = _
  rw [← hmap, referenceUV_vectorMeasure_map_comp _ P D hP hD, referenceUV_vectorMeasure_map_comp _ E A hE hA]
  have hs : IsFiniteMeasure σ.variation := isFiniteMeasure_of_le _ hσ
  apply referenceUV_vectorMeasure_map_eq_of_ae σ _ _ (hD.comp hP) (hA.comp hE)
  filter_upwards [hpins] with p hp
  exact scalarDisplacement_sourceProduct L j p hp.1 hp.2

/-- The pinned scalar product becomes nested scalar convolutions
after taking the relative displacement. -/
theorem referenceUV_torusScalarSourceProduct_eq_nestedConvolution
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (j : Fin 0 ⊕ Fin 2)
    (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    [IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let ρ : VectorMeasure (ReferenceUVSquareTorus L) ℂ := volume.withDensityᵥ v
    let D := referenceUV_torusScalarDisplacement L
    let C := referenceUV_torusScalarConvolution L (ν.map (fun x => -D x)) ρ
    letI := referenceUV_torusScalarConvolution_finiteVariation L (ν.map (fun x => -D x)) ρ
    (referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j μ ν).map D =
      referenceUV_torusScalarConvolution L (μ.map D) C := by
  intro ρ D C
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A (z : G × G) := z.1+z.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  let V := (ν.map (fun x => -D x)).prod ρ B
  have hC : C = V.map A := rfl
  have hs : (μ.map D).prod C B =
      ((μ.map D).prod V B).map (Prod.map id A) := by
    have H := vectorMeasure_prod_map_map (μ.map D) V id A measurable_id hA
    rw [hC]
    change (μ.map D).prod (V.map A) B = _
    have hI : (μ.map D).map id = μ.map D := by
      ext S hS
      rw [VectorMeasure.map_apply _ measurable_id hS, Set.preimage_id]
    rw [hI] at H
    exact H
  have h := referenceUV_torusScalarSourceProduct_map_displacement L v hv hev j μ ν hμ hν
  dsimp only at h
  rw [h]
  change ((μ.map D).prod V B).map (A ∘ Prod.map id A) = ((μ.map D).prod C B).map A
  rw [hs, referenceUV_vectorMeasure_map_comp _ _ A (measurable_id.prodMap hA) hA]

/-- Reflection distributes through the convolution of signed scalar
measures, preserving its orientation in the marked product. -/
theorem referenceUV_torusScalarConvolution_map_neg
    (L : ℝ) [Fact (0 < L)] (μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    (referenceUV_torusScalarConvolution L μ ν).map Neg.neg =
      referenceUV_torusScalarConvolution L (μ.map Neg.neg) (ν.map Neg.neg) := by
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A (z : G × G) := z.1+z.2
  have hA : Measurable A := measurable_fst.add measurable_snd
  let I : G → G := Neg.neg
  have hI : Measurable I := measurable_neg
  change ((μ.prod ν B).map A).map I = (((μ.map I).prod (ν.map I) B)).map A
  rw [referenceUV_vectorMeasure_map_comp _ A I hA hI,
    vectorMeasure_prod_map_map μ ν I I hI hI,
    referenceUV_vectorMeasure_map_comp _ _ A (hI.prodMap hI) hA]
  congr 1
  funext z
  exact neg_add _ _

end TiltedIsing.Impl.RG
