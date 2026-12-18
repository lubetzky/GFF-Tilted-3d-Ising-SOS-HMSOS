-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCauchyPairing
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Tactic

/-! # Fourier inversion of the plane kinetic density (B1, degree two)

For a smooth compactly supported multiplier `m` on `ℝ × ℝ`, the continuous inverse Fourier
interpolation `shellInverseFourierInterpolation m` is the inverse Fourier transform of `m` with the
source normalisation and positive phase: it is integrable and its positive-phase Fourier pairing
at `k` is `m (-k)`.  The proof transports `m` to a Schwartz function on the Euclidean plane
(`HasCompactSupport.toSchwartzMap`) and uses Fourier inversion on the Schwartz space, as in
`exists_schwartz_fourier` of the Ward test profiles. -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The Schwartz transport of a smooth compactly supported multiplier: the inverse Fourier
transform `J` of `ξ ↦ m (2π ξ)` on the Euclidean plane is the inverse Fourier interpolation of
`m`, read through the coordinates. -/
theorem planeInverseFourier_schwartz {m : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) :
    ∃ J : 𝓢(ReferenceDensityGreenPlane, ℂ),
      (∀ x : ℝ × ℝ, shellInverseFourierInterpolation m x =
        J (referenceDensityPlaneCoords.symm x)) ∧
      ∀ ξ : ReferenceDensityGreenPlane, 𝓕 (J : ReferenceDensityGreenPlane → ℂ) ξ =
        m ((2 * Real.pi) • referenceDensityPlaneCoords ξ) := by
  classical
  set e : ReferenceDensityGreenPlane ≃L[ℝ] ℝ × ℝ := referenceDensityPlaneCoords with he
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  let g : ReferenceDensityGreenPlane → ℂ := fun ξ => m ((2 * Real.pi) • e ξ)
  have hgd : ContDiff ℝ ∞ g := hm.comp ((contDiff_const_smul (2 * Real.pi)).comp e.contDiff)
  have hgc : HasCompactSupport g :=
    hc.comp_homeomorph (e.toHomeomorph.trans (Homeomorph.smulOfNeZero (2 * Real.pi) hπ))
  let S : 𝓢(ReferenceDensityGreenPlane, ℂ) := hgc.toSchwartzMap hgd
  let J : 𝓢(ReferenceDensityGreenPlane, ℂ) := 𝓕⁻ S
  refine ⟨J, fun x => ?_, fun ξ => ?_⟩
  · have hJ : J (e.symm x) = ∫ v : ReferenceDensityGreenPlane,
        𝐞 (inner ℝ v (e.symm x)) • m ((2 * Real.pi) • e v) := by
      change (𝓕⁻ S : 𝓢(ReferenceDensityGreenPlane, ℂ)) (e.symm x) = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      rfl
    rw [hJ]
    have hmp : MeasurePreserving e volume volume := referenceDensityPlaneCoords_volumePreserving
    have h1 := hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun u : ℝ × ℝ => 𝐞 (inner ℝ (e.symm u) (e.symm x)) • m ((2 * Real.pi) • u))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1]
    have h2 : ∀ u : ℝ × ℝ, 𝐞 (inner ℝ (e.symm u) (e.symm x)) = 𝐞 (momentumPairing u x) := by
      intro u
      rw [← referenceDensityPlaneCoords_inner]
      simp [he]
    simp_rw [h2]
    have h3 := Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ)))
      (fun q : ℝ × ℝ => 𝐞 (momentumPairing ((2 * Real.pi)⁻¹ • q) x) • m q) (2 * Real.pi)
    have h4 : ∀ u : ℝ × ℝ, 𝐞 (momentumPairing ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • u)) x) •
        m ((2 * Real.pi) • u) = 𝐞 (momentumPairing u x) • m ((2 * Real.pi) • u) := by
      intro u
      rw [smul_smul, inv_mul_cancel₀ hπ, one_smul]
    simp_rw [h4] at h3
    rw [h3]
    have h5 : ∀ q : ℝ × ℝ, 𝐞 (momentumPairing ((2 * Real.pi)⁻¹ • q) x) • m q =
        m q * Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ)) := by
      intro q
      have harg : 2 * Real.pi * momentumPairing ((2 * Real.pi)⁻¹ • q) x = momentumPairing q x := by
        simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp
      rw [Circle.smul_def, Real.fourierChar_apply, harg, smul_eq_mul, mul_comm]
      congr 2
      ring
    simp_rw [h5]
    unfold shellInverseFourierInterpolation
    have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hfr]
    have hpos : (0 : ℝ) ≤ ((2 * Real.pi) ^ 2)⁻¹ := by positivity
    rw [abs_of_nonneg (by simpa using hpos)]
    rfl
  · have h1 : (𝓕 J : 𝓢(ReferenceDensityGreenPlane, ℂ)) = S := FourierInvPair.fourier_fourierInv_eq S
    have h2 : ⇑(𝓕 J : 𝓢(ReferenceDensityGreenPlane, ℂ)) =
        𝓕 (⇑J : ReferenceDensityGreenPlane → ℂ) := SchwartzMap.fourier_coe J
    rw [← h2, h1]
    rfl

/-- The inverse Fourier interpolation of a smooth compactly supported multiplier is integrable
and its positive-phase Fourier pairing at `k` is the multiplier at `-k`. -/
theorem planeInverseFourier_integrable_and_pairing {m : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) :
    Integrable (shellInverseFourierInterpolation m) ∧
      ∀ k : ℝ × ℝ, ∫ x : ℝ × ℝ, Complex.exp (Complex.I * ((momentumPairing k x : ℝ) : ℂ)) *
        shellInverseFourierInterpolation m x = m (-k) := by
  obtain ⟨J, hJ, hF⟩ := planeInverseFourier_schwartz hm hc
  set e : ReferenceDensityGreenPlane ≃L[ℝ] ℝ × ℝ := referenceDensityPlaneCoords with he
  have hmp : MeasurePreserving e volume volume := referenceDensityPlaneCoords_volumePreserving
  have hfun : shellInverseFourierInterpolation m = fun x => J (e.symm x) := funext hJ
  refine ⟨?_, fun k => ?_⟩
  · rw [hfun]
    have hI : Integrable (fun ξ => J ξ) volume := J.integrable
    refine (hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding
      (g := fun x : ℝ × ℝ => J (e.symm x))).mp ?_
    simpa [Function.comp_def] using hI
  · have hπ : (2 * Real.pi) ≠ 0 := by positivity
    have h1 := hmp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x : ℝ × ℝ => Complex.exp (Complex.I * ((momentumPairing k x : ℝ) : ℂ)) *
        J (e.symm x))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [hfun]
    simp only []
    rw [← h1]
    set w : ReferenceDensityGreenPlane := e.symm ((-(2 * Real.pi)⁻¹) • k) with hw
    have h2 := hF w
    have hew : (2 * Real.pi) • e w = -k := by
      simp only [hw, ContinuousLinearEquiv.apply_symm_apply, neg_smul]
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hπ, one_smul]
    rw [hew] at h2
    rw [← h2, Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only []
    have harg : (2 * Real.pi) * (-(inner ℝ ξ w)) = momentumPairing k (e ξ) := by
      rw [hw, ← referenceDensityPlaneCoords_inner]
      simp only [he, ContinuousLinearEquiv.apply_symm_apply]
      simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, neg_mul]
      field_simp
      ring
    rw [Circle.smul_def, Real.fourierChar_apply, harg, smul_eq_mul]
    simp only [mul_comm]

end TiltedIsing.Impl.Reference.Packet7R1
