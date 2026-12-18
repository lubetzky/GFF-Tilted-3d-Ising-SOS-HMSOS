-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularHalfGaussianProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothingLinear
import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusActualScalarProduct

/-! # Signed scalar products with zero or one half smoothing -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The weighted variation of a signed scalar displacement measure. -/
@[expose] noncomputable def packet7C3ScalarEdgeMass (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) : ℝ≥0∞ :=
  ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂μ.variation

/-- The weighted mass of a signed difference of convolutions, with the
second input reflected in both products. -/
theorem packet7C3ScalarConvolution_reflectedDifference_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (A A' B B' : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure A.variation] [IsFiniteMeasure A'.variation]
    [IsFiniteMeasure B.variation] [IsFiniteMeasure B'.variation] :
    let w := packet7C3ScalarEdgeMass L κ
    let C := referenceUV_torusScalarConvolution L
    w (C A (B.map Neg.neg) - C A' (B'.map Neg.neg)) ≤
      w (A-A') * w B + w A' * w (B-B') := by
  intro w C
  have : IsFiniteMeasure (A-A').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure (B-B').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hmap : B.map Neg.neg - B'.map Neg.neg = (B-B').map Neg.neg :=
    (map_sub (VectorMeasure.mapGm Neg.neg) B B').symm
  have : IsFiniteMeasure (B.map Neg.neg - B'.map Neg.neg).variation := by
    rw [hmap]
    infer_instance
  rw [referenceUV_torusScalarConvolution_sub L, hmap]
  let U := C (A-A') (B.map Neg.neg)
  let V := C A' ((B-B').map Neg.neg)
  have hsum : w (U+V) ≤ w U+w V :=
    (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  refine hsum.trans (add_le_add ?_ ?_)
  · exact (referenceUV_torusScalarConvolution_weightedVariation_le L κ hκ _ _).trans
      (mul_le_mul' le_rfl (referenceUV_torusScalarEdgeVariation_map_neg_le L κ B))
  · exact (referenceUV_torusScalarConvolution_weightedVariation_le L κ hκ _ _).trans
      (mul_le_mul' le_rfl (referenceUV_torusScalarEdgeVariation_map_neg_le L κ (B-B')))

/-- For the two-source equation, the unsmoothed output pays a half smoothing
on each input. A half-smoothed output pays a half smoothing on the first
input and a full smoothing on the second. The estimates keep the signed
difference on its own input before taking variation. -/
theorem nativeUVTorusScalarSourceProduct_difference_halfVariance_le
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (hside : 1 ≤ L)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 0 ⊕ Fin 2)
    (μ μ' ν ν' : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure μ'.variation]
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure ν'.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hμ' : ∀ᵐ x ∂μ'.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ x ∂ν.variation, x (.inr 1) = 0)
    (hν' : ∀ᵐ x ∂ν'.variation, x (.inr 1) = 0) :
    let G := ReferenceUVSquareTorus L
    let v := nativeUVTorusPotential L w hL hw
    let u := nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos hw (by positivity))
    let ρ := (volume : Measure G).withDensityᵥ v
    let q := (volume : Measure G).withDensityᵥ u
    let D := referenceUV_torusScalarDisplacement L
    let P := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j
    let C := referenceUV_torusScalarConvolution L
    let mass := packet7C3ScalarEdgeMass L κ
    let H := fun U => mass (C q (U.map D))
    let F := fun U => mass (C ρ (U.map D))
    let δ := (P μ ν - P μ' ν').map D
    mass δ ≤ H (μ-μ') * H ν + H μ' * H (ν-ν') ∧
      mass (C q δ) ≤ H (μ-μ') * F ν + H μ' * F (ν-ν') := by
  intro G v u ρ q D P C mass H F δ
  let K : Set ℝ := {w / Real.sqrt 2, w}
  have hK : IsCompact K := isCompact_singleton.insert _
  have hpos : K ⊆ Set.Ioi 0 := by
    intro a ha
    rcases (show a = w / Real.sqrt 2 ∨ a = w from by simpa [K] using ha) with rfl | rfl
    · exact div_pos hw (by positivity)
    · exact hw
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos 0 le_rfl
  have hq := hPot (w / Real.sqrt 2) (by simp [K]) L hL hside
  have hv := hPot w (by simp [K]) L hL hside
  have : IsFiniteMeasure q.variation := referenceUV_torusContinuousDensity_finiteVariation L u hq.continuous
  have : IsFiniteMeasure ρ.variation := referenceUV_torusContinuousDensity_finiteVariation L v hv.continuous
  have hqR : q.map Neg.neg = q := referenceUV_torusPotentialDensity_map_neg_eq L u hq.continuous hq.even
  have hρR : ρ.map Neg.neg = ρ := referenceUV_torusPotentialDensity_map_neg_eq L v hv.continuous hv.even
  have hR (U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) (p : VectorMeasure G ℂ)
      [IsFiniteMeasure U.variation] [IsFiniteMeasure p.variation] (hp : p.map Neg.neg = p) :
      C p (U.map (fun x => -D x)) = (C p (U.map D)).map Neg.neg := by
    rw [referenceUV_torusScalarConvolution_map_neg, hp,
      referenceUV_vectorMeasure_map_comp U D Neg.neg (referenceUV_torusScalarDisplacement_measurable L)
        measurable_neg]
    rfl
  have hP (U V : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
      (hU : ∀ᵐ x ∂U.variation, x (.inr 1) = 0) (hV : ∀ᵐ x ∂V.variation, x (.inr 1) = 0) :
      (P U V).map D = C (C q (U.map D)) ((C q (V.map D)).map Neg.neg) ∧
      C q ((P U V).map D) = C (C q (U.map D)) ((C ρ (V.map D)).map Neg.neg) := by
    obtain ⟨ha,hb⟩ := nativeUVTorusScalarSourceProduct_halfVariance_of_pins L w hL hw hside j U V hU hV
    exact ⟨ha.trans (congrArg (C (C q (U.map D))) (hR V q hqR)),
      hb.trans (congrArg (C (C q (U.map D))) (hR V ρ hρR))⟩
  have hμd : IsFiniteMeasure (μ-μ').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hνd : IsFiniteMeasure (ν-ν').variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hfin (U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) (p : VectorMeasure G ℂ)
      [IsFiniteMeasure U.variation] [IsFiniteMeasure p.variation] :
      IsFiniteMeasure (C p (U.map D)).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L p (U.map D)
  have hdiff (U V : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) (p : VectorMeasure G ℂ)
      [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
      [IsFiniteMeasure (U-V).variation] [IsFiniteMeasure p.variation] :
      C p (U.map D) - C p (V.map D) = C p ((U-V).map D) := by
    dsimp only [C]
    rw [show (U-V).map D = U.map D - V.map D from map_sub (VectorMeasure.mapGm D) U V,
      referenceUV_torusScalarConvolution_comm L p (U.map D),
      referenceUV_torusScalarConvolution_comm L p (V.map D)]
    have : IsFiniteMeasure (U.map D - V.map D).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    rw [referenceUV_torusScalarConvolution_comm L p (U.map D - V.map D)]
    exact (map_sub (referenceUV_torusScalarRightConvolve L p) (U.map D) (V.map D)).symm
  have hδ : δ = (P μ ν).map D - (P μ' ν').map D := map_sub (VectorMeasure.mapGm D) _ _
  have hf₁ : IsFiniteMeasure ((P μ ν).map D).variation := by
    have := referenceUV_torusScalarProduct_finiteVariation L v hv.continuous j μ ν
    infer_instance
  have hf₂ : IsFiniteMeasure ((P μ' ν').map D).variation := by
    have := referenceUV_torusScalarProduct_finiteVariation L v hv.continuous j μ' ν'
    infer_instance
  have hd : IsFiniteMeasure ((P μ ν).map D - (P μ' ν').map D).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hc : C q δ = C q ((P μ ν).map D) - C q ((P μ' ν').map D) := by
    rw [hδ]
    dsimp only [C]
    rw [referenceUV_torusScalarConvolution_comm L q (_-_),
      referenceUV_torusScalarConvolution_comm L q ((P μ ν).map D),
      referenceUV_torusScalarConvolution_comm L q ((P μ' ν').map D)]
    exact map_sub (referenceUV_torusScalarRightConvolve L q) _ _
  obtain ⟨ha,hb⟩ := hP μ ν hμ hν
  obtain ⟨ha',hb'⟩ := hP μ' ν' hμ' hν'
  have bound (p : VectorMeasure G ℂ) [IsFiniteMeasure p.variation] :
      mass (C (C q (μ.map D)) ((C p (ν.map D)).map Neg.neg) -
        C (C q (μ'.map D)) ((C p (ν'.map D)).map Neg.neg)) ≤
      H (μ-μ') * mass (C p (ν.map D)) + H μ' * mass (C p ((ν-ν').map D)) := by
    have := hfin μ q
    have := hfin μ' q
    have := hfin ν p
    have := hfin ν' p
    simpa only [hdiff μ μ' q, hdiff ν ν' p, H] using
      packet7C3ScalarConvolution_reflectedDifference_le L κ hκ
        (C q (μ.map D)) (C q (μ'.map D)) (C p (ν.map D)) (C p (ν'.map D))
  constructor
  · rw [hδ, ha, ha']
    exact bound q
  · rw [hc, hb, hb']
    exact bound ρ

end TiltedIsing.Impl.Reference
