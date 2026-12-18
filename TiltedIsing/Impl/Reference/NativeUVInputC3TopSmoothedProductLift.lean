-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedReadout
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopGaussianVolume
import TiltedIsing.Impl.RG.ReferencePlanarWidthGaussian
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductConvolution
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import all TiltedIsing.Impl.RG.ReferenceUVContractionProductDifference
import Mathlib.Tactic
import Mathlib.MeasureTheory.VectorMeasure.TotalVariation

/-! # Spatial product for the finite-cutoff smoothed scalar -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Keeping the signed pinned coefficient and the Gaussian as separate
factors realizes the actual smoothed measure as a folded sum. -/
theorem nativeUVC3TopSmoothed_eq_foldedProduct
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hside : w ≤ L) (t : NativeUVC3TopDilation) (M r : ℕ) (χ : Fin 2 → Bool)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (heven : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z) :
    let v := nativeUVTorusPotential L w hL hw
    let U := nativeUVC3TopCoefficient L w hL hw t 0 M r χ Fin.elim0 (.inr 1)
    let lift := referenceUV_squareCellLift L
    let ρ := volume.withDensityᵥ (referencePlanar_widthPotential w)
    nativeUVC3TopSmoothed L w hL hw t M r χ =
      (U.prod ρ (ContinuousLinearMap.mul ℝ ℂ)).map
        (fun p => lift (referenceUV_toSquareTorus L (p.1 (.inr 1)-p.1 (.inr 0)+p.2))) := by
  intro v U lift ρ
  let vertices : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  letI finiteU : IsFiniteMeasure U.variation :=
    topCoefficient_finiteVariation L hL w hw hv t 0 M χ Fin.elim0 (.inr 1)
  let G := ReferenceUVSquareTorus L
  let μ := (volume : Measure G).withDensityᵥ v
  letI finiteμ : IsFiniteMeasure μ.variation :=
    referenceUV_torusContinuousDensity_finiteVariation L v hv
  let d := referenceUV_torusScalarDisplacement L
  let q := referenceUV_toSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let add (x : G × G) := x.1+x.2
  have hd : Measurable d := referenceUV_torusScalarDisplacement_measurable L
  have hq : Measurable q := referenceUV_toSquareTorus_measurable L
  have hl : Measurable lift := referenceUV_squareCellLift_measurable L
  have ha : Measurable add := measurable_fst.add measurable_snd
  have hi := referencePlanar_widthPotential_integrable w hw.ne'
  letI finiteρ : IsFiniteMeasure ρ.variation := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ hi]
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral
  have hρ : ρ.map q = μ := nativeUVC3TopGaussian_map_eq_torus L w hL hw hside hv heven
  rw [nativeUVC3TopSmoothed_eq_lifted L w hL hw t M r χ hv]
  change (referenceUV_torusScalarSmoothDisplacement L μ U).map lift = _
  rw [referenceUV_torusScalarSmoothDisplacement_apply L μ U]
  change (((U.map d).prod μ B).map add).map lift = _
  rw [← hρ, vectorMeasure_prod_map_map U ρ d q hd hq,
    referenceUV_vectorMeasure_map_comp _ _ _ (hd.prodMap hq) ha,
    referenceUV_vectorMeasure_map_comp _ _ _ (ha.comp (hd.prodMap hq)) hl]
  congr 1

/-- Folding a signed measure whose displacements lie in the central
cell changes none of its values. With a tail, its variation bounds
both the mass moved out and the mass moved in. -/
theorem nativeUV_map_etvDist_le_of_eqOn
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (f g : X → Y) (hf : Measurable f) (hg : Measurable g)
    (s : Set X) (hs : MeasurableSet s) (he : s.EqOn f g) :
    VectorMeasure.etvDist (μ.map f) (μ.map g) ≤ 2*μ.variation sᶜ := by
  have hsame : (μ.restrict s).map f = (μ.restrict s).map g := by
    ext A hA
    rw [VectorMeasure.map_apply _ hf hA, VectorMeasure.map_apply _ hg hA,
      VectorMeasure.restrict_apply _ hs (hf hA), VectorMeasure.restrict_apply _ hs (hg hA)]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage]
    by_cases hx : x ∈ s
    · rw [he hx]
    · simp [hx]
  have hdiff : μ.map f-μ.map g = (μ.restrict sᶜ).map f-(μ.restrict sᶜ).map g := by
    conv_lhs => rw [← VectorMeasure.restrict_add_restrict_compl (v := μ) hs]
    change VectorMeasure.mapGm f _ - VectorMeasure.mapGm g _ = _
    rw [map_add, map_add]
    simp only [VectorMeasure.mapGm_apply, hsame, add_sub_add_left_eq_sub]
  have hm (a : X → Y) (ha : Measurable a) :
      ((μ.restrict sᶜ).map a).variation univ ≤ μ.variation sᶜ := by
    refine (VectorMeasure.variation_map_le univ).trans_eq ?_
    rw [Measure.map_apply ha MeasurableSet.univ, preimage_univ,
      VectorMeasure.variation_restrict hs.compl, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  unfold VectorMeasure.etvDist
  rw [hdiff, two_mul]
  exact (VectorMeasure.variation_sub_le univ).trans (add_le_add (hm f hf) (hm g hg))

/-- The difference of two independent coefficient products is bounded
by the variation of the two single-factor differences. -/
theorem nativeUV_prod_etvDist_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ μ' : VectorMeasure X ℂ) (ν ν' : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    VectorMeasure.etvDist (μ.prod ν B) (μ'.prod ν' B) ≤
      ‖B‖ₑ*(VectorMeasure.etvDist μ μ'*ν.variation univ+
        μ'.variation univ*VectorMeasure.etvDist ν ν') := by
  intro B
  letI finiteLeft : IsFiniteMeasure (μ-μ').variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  letI finiteRight : IsFiniteMeasure (ν-ν').variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hl : μ.prod ν B = (μ-μ').prod ν B+μ'.prod ν B := by
    rw [← complexMeasure_prod_add_left, sub_add_cancel]
  have hr : μ'.prod ν B = μ'.prod (ν-ν') B+μ'.prod ν' B := by
    rw [← complexMeasure_prod_add_right, sub_add_cancel]
  have he : μ.prod ν B - μ'.prod ν' B = (μ-μ').prod ν B + μ'.prod (ν-ν') B := by
    rw [hl, hr, ← add_assoc, add_sub_cancel_right]
  have hv (A : VectorMeasure X ℂ) (C : VectorMeasure Y ℂ)
      [IsFiniteMeasure A.variation] [IsFiniteMeasure C.variation] :
      (A.prod C B).variation univ ≤ ‖B‖ₑ*(A.variation univ*C.variation univ) := by
    refine (VectorMeasure.variation_prod_le (μ := A) (ν := C) (B := B) univ).trans_eq ?_
    rw [Measure.smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod]
  unfold VectorMeasure.etvDist
  rw [he, mul_add]
  exact (VectorMeasure.variation_add_le univ).trans (add_le_add (hv _ _) (hv _ _))

end TiltedIsing.Impl.Reference
