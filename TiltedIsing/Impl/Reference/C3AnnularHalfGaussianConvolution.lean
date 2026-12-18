-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularHalfGaussian
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolution
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Half-variance factorization of the signed smoothing measure -/

public section

open MeasureTheory Filter UnitAddTorus Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem squareTorus_ext_of_densityPhases (L : ℝ) (hL : 0 < L)
    {μ ν : VectorMeasure (ReferenceUVSquareTorus L) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ p : ℤ × ℤ,
      (∫ᵛ x, referenceUV_densityPhase L p x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∫ᵛ x, referenceUV_densityPhase L p x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) : μ = ν := by
  let e := AddCircle.homeomorphAddCircle L (1 : ℝ) hL.ne' one_ne_zero
  let Q : ReferenceUVSquareTorus L ≃ₜ UnitAddTorus (Fin 2) :=
    (e.prodCongr e).trans (Homeomorph.piFinTwo fun _ => UnitAddCircle).symm
  refine referenceUV_liftKernel_ext_of_twistedFourierTests Q Q.continuous.measurable Q.symm
    Q.symm.continuous.measurable (.of_forall Q.symm_apply_apply) (.of_forall Q.symm_apply_apply)
    (fun _ => 1) measurable_const (fun _ => norm_one) ?_
  intro p
  have hchar (x : ReferenceUVSquareTorus L) :
      mFourier p (Q x) = referenceUV_densityPhase L (-p 0, -p 1) x := by
    have hc (j : ℤ) (z : AddCircle L) : fourier j (e z) = fourier j z := by
      refine Quotient.inductionOn z ?_
      intro y
      change fourier j (e (y : AddCircle L)) = _
      rw [show e (y : AddCircle L) = ((y * (L⁻¹ * 1) : ℝ) : UnitAddCircle) from
        AddCircle.homeomorphAddCircle_apply_mk L (1 : ℝ) hL.ne' one_ne_zero y,
        fourier_coe_apply, fourier_coe_apply]
      congr 1
      push_cast
      ring
    change (∏ i : Fin 2, fourier (p i) (Q x i)) = _
    rw [Fin.prod_univ_two]
    change fourier (p 0) (e x.1) * fourier (p 1) (e x.2) = _
    simp only [hc, referenceUV_densityPhase, neg_neg]
  simpa only [mul_one, hchar] using h (-p 0, -p 1)

private theorem densityMeasure_finiteVariation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (hf : Integrable f μ) :
    IsFiniteMeasure (μ.withDensityᵥ f).variation := by
  rw [Measure.variation_withDensityᵥ hf]
  exact ⟨by simpa [MeasureTheory.withDensity_apply] using
    (show (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤ from hf.2)⟩

/-- In unnormalized Haar units, convolution of the two half-variance
Gaussians is the exact transported interaction measure. The identity is
of signed measures and can be used before taking any variation norm. -/
theorem nativeUVTorusPotential_halfVariance_convolution (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (hside : 1 ≤ L) :
    let q := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ
      (nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos hw (by positivity)))
    referenceUV_torusScalarConvolution L q q =
      volume.withDensityᵥ (nativeUVTorusPotential L w hL hw) := by
  intro q
  let f := nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos hw (by positivity))
  let v := nativeUVTorusPotential L w hL hw
  let G := ReferenceUVSquareTorus L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let μ := (volume : Measure G).withDensityᵥ v
  have hh : 0 < w / Real.sqrt 2 := div_pos hw (by positivity)
  let K : Set ℝ := {w / Real.sqrt 2, w}
  have hK : IsCompact K := isCompact_singleton.insert _
  have hpos : K ⊆ Ioi 0 := by
    intro a ha
    rcases (show a = w / Real.sqrt 2 ∨ a = w from by simpa [K] using ha) with rfl | rfl
    · exact hh
    · exact hw
  obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos 0 (le_refl 0)
  have hq : Continuous f := (H (w / Real.sqrt 2) (by simp [K]) L hL hside).continuous
  have hv : Continuous v := (H w (by simp [K]) L hL hside).continuous
  have hfi : Integrable f := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvi : Integrable v := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let finQ : IsFiniteMeasure q.variation := densityMeasure_finiteVariation volume f hfi
  let finV : IsFiniteMeasure μ.variation := densityMeasure_finiteVariation volume v hvi
  let finC : IsFiniteMeasure (referenceUV_torusScalarConvolution L q q).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L q q
  change referenceUV_torusScalarConvolution L q q = μ
  apply squareTorus_ext_of_densityPhases L hL
  intro p
  let D := referenceUV_densityPhase L p
  have hDm := (continuous_densityPhase L p).measurable
  have hDn (x : G) : ‖D x‖ ≤ 1 := by
    unfold D referenceUV_densityPhase
    simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one, le_refl]
  have hDi : q.Integrable D := Integrable.of_bound hDm.aestronglyMeasurable 1 (.of_forall hDn)
  have hpair₁ : (∫ᵛ x, D x ∂[B; q]) = referenceUV_potentialFourier L f p := by
    rw [referenceUV_pair_withDensityᵥ _ f hfi D hDm 1 hDn]
    simp only [referenceUV_potentialFourier, D, mul_comm]
  have hpair₂ : (∫ᵛ x, D x ∂[B; μ]) = referenceUV_potentialFourier L v p := by
    rw [referenceUV_pair_withDensityᵥ _ v hvi D hDm 1 hDn]
    simp only [referenceUV_potentialFourier, D, mul_comm]
  change (∫ᵛ x, D x ∂[B; referenceUV_torusScalarConvolution L q q]) = ∫ᵛ x, D x ∂[B; μ]
  rw [referenceUV_torusScalarConvolution_pair L q q D hDm 1 hDn, hpair₂]
  simp_rw [show ∀ x y, D (x+y) = D x * D y from densityPhase_add L p,
    fun x => referenceUV_pair_const_mul q D hDi (D x)]
  let c := ∫ᵛ x, D x ∂[B; q]
  change (∫ᵛ x, D x * c ∂[B; q]) = _
  simp_rw [mul_comm (D _) c]
  rw [referenceUV_pair_const_mul q D hDi, show c = referenceUV_potentialFourier L f p from hpair₁, hpair₁]
  exact nativeUVTorusPotential_halfVariance_fourier L w hL hw p

end TiltedIsing.Impl.Reference
