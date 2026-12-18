-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
import TiltedIsing.Impl.Height.LogKernelIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The anisotropic Fourier covariance, Corollary 5.57 [`cor:height-covariance-limit`] -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Height
open scoped ComplexConjugate RealInnerProductSpace ContDiff

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "PlaneEquiv" => (Plane ≃ₗ[ℝ] Plane)

private theorem det_ne_zero (e : PlaneEquiv) :
    LinearMap.det e.toLinearMap ≠ 0 := by
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

private theorem integral_comp_planeEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : PlaneEquiv) (f : Plane → E) :
    (∫ x, f (e x)) = |(LinearMap.det e.toLinearMap)⁻¹| • ∫ x, f x := by
  have h := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := volume) f
  change (∫ x, f x ∂ Measure.map e.toLinearMap volume) = (∫ x, f (e x)) at h
  rw [← h, Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_ne_zero e),
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem inner_inverseTranspose (AD Ld : PlaneEquiv)
    (hL : HmsosInverseTranspose AD Ld) (q x : Plane) :
    inner ℝ q (Ld x) = inner ℝ (AD.symm q) x := by
  have hq : q = ∑ i : Fin 2, q i • (PiLp.single 2 i 1 : Plane) := by
    let b := PiLp.basisFun 2 ℝ (Fin 2)
    simpa only [b, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr q).symm
  have hAD (j : Fin 2) : AD.symm q j = ∑ i : Fin 2, q i * AD.symm (PiLp.single 2 i 1) j := by
    conv_lhs => rw [hq]
    simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply]
  change (∑ i : Fin 2, inner ℝ (q i) (Ld x i)) =
    ∑ j : Fin 2, inner ℝ (AD.symm q j) (x j)
  unfold HmsosInverseTranspose at hL
  simp only [Real.inner_apply, hL, hAD]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The change of variables in the exact source covariance. The factors
from transporting both tests cancel against the spatial change of variables,
leaving the inverse determinant of the spectral matrix. -/
theorem diagonalHeightFourierCovariance_eq_gffCovariance
    (aStar : ℝ) (ha : 0 ≤ aStar) (AD Ld : PlaneEquiv) (hLd : HmsosInverseTranspose AD Ld)
    (F G : HmsosSmoothTest) (hF : ∫ u, F.1 u = 0) (hG : ∫ u, G.1 u = 0) :
    diagonalHeightFourierCovariance aStar AD F.1 G.1 =
      (TiltedIsing.gffCovariance (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|))
        Ld F.1 G.1 : ℂ) := by
  let d := |LinearMap.det AD.toLinearMap|
  let v := |(LinearMap.det Ld.toLinearMap)⁻¹|
  let f : Plane → ℝ := F.1 ∘ Ld.symm
  let g : Plane → ℝ := G.1 ∘ Ld.symm
  have hv : v ≠ 0 := abs_ne_zero.mpr (inv_ne_zero (det_ne_zero Ld))
  have hfc : HasCompactSupport f :=
    F.2.2.comp_homeomorph Ld.symm.toContinuousLinearEquiv.toHomeomorph
  have hgc : HasCompactSupport g :=
    G.2.2.comp_homeomorph Ld.symm.toContinuousLinearEquiv.toHomeomorph
  have hf : ContDiff ℝ ∞ f := F.2.1.comp Ld.symm.toContinuousLinearEquiv.contDiff
  have hg : ContDiff ℝ ∞ g := G.2.1.comp Ld.symm.toContinuousLinearEquiv.contDiff
  have hf0 : ∫ x, f x = 0 := by
    have h := integral_comp_planeEquiv Ld f
    simp only [f, Function.comp_apply, LinearEquiv.symm_apply_apply, hF, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hv
  have hg0 : ∫ x, g x = 0 := by
    have h := integral_comp_planeEquiv Ld g
    simp only [g, Function.comp_apply, LinearEquiv.symm_apply_apply, hG, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hv
  have hfourier (J : Plane → ℝ) (q : Plane) :
      logKernelFourierTransform J (AD.symm q) =
        (v : ℂ) * logKernelFourierTransform (J ∘ Ld.symm) q := by
    unfold logKernelFourierTransform
    simpa only [Function.comp_apply, LinearEquiv.symm_apply_apply,
      inner_inverseTranspose AD Ld hLd, Complex.real_smul] using
      integral_comp_planeEquiv Ld (fun x =>
        Complex.exp (-((inner ℝ q x : ℝ) : ℂ) * Complex.I) * (J (Ld.symm x) : ℂ))
  let K (x y : Plane) : ℝ := -(2 * Real.pi)⁻¹ * Real.log ‖x - y‖
  have hspace :
      (∫ x, ∫ y, F.1 x * G.1 y * K (Ld x) (Ld y)) =
      v * (v * TiltedIsing.gffCovariance 1 (LinearEquiv.refl ℝ Plane) f g) := by
    have hinner (x : Plane) :
        (∫ y, F.1 x * G.1 y * K (Ld x) (Ld y)) =
        v * (∫ y, f (Ld x) * g y * K (Ld x) y) := by
      simpa only [f, g, Function.comp_apply, LinearEquiv.symm_apply_apply, smul_eq_mul] using
        integral_comp_planeEquiv Ld (fun y => f (Ld x) * g y * K (Ld x) y)
    simp_rw [hinner, integral_const_mul]
    rw [integral_comp_planeEquiv Ld (fun x => ∫ y, f x * g y * K x y)]
    simp [v, K, TiltedIsing.gffCovariance]
  let S (p : Plane) : ℂ :=
    logKernelFourierTransform F.1 p * conj (logKernelFourierTransform G.1 p) /
      (‖AD p‖ ^ 2 : ℝ)
  have hspec :
      (∫ p, S p) = ((d⁻¹ : ℝ) : ℂ) * ((v : ℂ) * (v : ℂ)) *
        ∫ p, logKernelSpectralIntegrand f g p := by
    have h := integral_comp_planeEquiv AD (S ∘ AD.symm)
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, abs_inv, Complex.real_smul] at h
    rw [h]
    have he (q : Plane) : S (AD.symm q) =
        ((v : ℂ) * (v : ℂ)) * logKernelSpectralIntegrand f g q := by
      dsimp only [S]
      rw [hfourier F.1, hfourier G.1, LinearEquiv.apply_symm_apply]
      simp only [map_mul, Complex.conj_ofReal, logKernelSpectralIntegrand]
      push_cast
      rw [div_eq_mul_inv]
      ring
    simp_rw [he, integral_const_mul]
    simp only [d]
    ring
  have hid := gffLimits_logKernelGff_frozen f g hf hg hfc hgc hf0 hg0
  change (aStar : ℂ) * (∫ p, S p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = _
  have hscaled : (aStar : ℂ) * (∫ p, S p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      (aStar : ℂ) * ((d⁻¹ : ℝ) : ℂ) * ((v : ℂ) * (v : ℂ)) *
        ((∫ p, logKernelSpectralIntegrand f g p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) := by
    rw [hspec]
    ring
  rw [hscaled]
  push_cast
  rw [hid]
  change _ = (((Real.sqrt (aStar / d)) ^ 2 *
    (∫ x, ∫ y, F.1 x * G.1 y * K (Ld x) (Ld y)) : ℝ) : ℂ)
  rw [hspace, Real.sq_sqrt (div_nonneg ha (abs_nonneg _))]
  push_cast
  ring

end
end TiltedIsing.Impl.Transfer
end
