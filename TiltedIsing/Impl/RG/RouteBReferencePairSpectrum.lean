-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverScalar
import all TiltedIsing.Impl.RG.MarkedBudgetFullReadout
import TiltedIsing.Impl.Reference.C3SeedShellCovarianceTransport

/-! # The physical receiver's pair test in the compact-width momentum units -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Pl" => ReferenceSamplingPlane

/-- The Fourier spectrum of the cross-correlation evaluates the first
profile at positive momentum and the second at negative momentum.
The inverse transform uses the exact displacement of the receiver. -/
theorem routeB_pairKernel_eq_compactFourier (D : AdaptedInfraredCutoffData)
    (J₁ J₂ : 𝓢(Pl, ℂ)) (x : Pos 0 2) :
    let P := packet7C3Parameters D
    let s := packet7InitialRadius D / 2
    let F (J : 𝓢(Pl, ℂ)) (k : ℝ × ℝ) :=
      𝓕 (J : Pl → ℂ) ((2 * Real.pi)⁻¹ • packet8Coords.symm k)
    (∫ z : Pl, J₁ (z + PlaneContract.displacement D x) * J₂ z) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ p : ℝ × ℝ, (F J₁ (P.chart p) * F J₂ (-(P.chart p))) *
          Complex.exp (Complex.I *
            ((GMT20Parameters.dot p (x (.inr 0) - x (.inr 1)) / s : ℝ) : ℂ)) := by
  intro P s F
  let y := PlaneContract.displacement D x
  let neg : Pl ≃L[ℝ] Pl := ContinuousLinearEquiv.neg ℝ
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ neg J₁)
  have hH : (∫ z : Pl, J₁ (z + y) * J₂ z) = H (-y) := by
    rw [SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    change J₁ (z + y) * J₂ z = J₂ z * J₁ (-(-y - z))
    rw [show -(-y - z) = z + y by abel, mul_comm]
  have hSpec (ξ : Pl) : 𝓕 (H : Pl → ℂ) (-ξ) =
      𝓕 (J₁ : Pl → ℂ) ξ * 𝓕 (J₂ : Pl → ℂ) (-ξ) := by
    change 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ neg J₁)) (-ξ) = _
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    simp only [SchwartzMap.fourier_coe]
    change _ * (𝓕 ((J₁ : Pl → ℂ) ∘ (LinearIsometryEquiv.neg ℝ : Pl ≃ₗᵢ[ℝ] Pl))) (-ξ) = _
    rw [Real.fourier_comp_linearIsometry]
    change _ * 𝓕 (J₁ : Pl → ℂ) (-(-ξ)) = _
    rw [neg_neg, mul_comm]
  let f (ξ : Pl) := 𝓕 (H : Pl → ℂ) (-ξ) *
    Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ ξ y : ℝ) : ℂ))
  have hInv : H (-y) = ∫ ξ, f ξ := by
    calc
      H (-y) = 𝓕⁻ (𝓕 (H : Pl → ℂ)) (-y) := by
        rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
        simp
      _ = ∫ ξ, f ξ := by
        rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourier_eq']
        apply integral_congr_ae
        filter_upwards with ξ
        simp only [f, inner_neg_right, Function.comp_apply, smul_eq_mul]
        rw [mul_comm]
        congr 2
        push_cast
        ring
  let m (k : ℝ × ℝ) := F J₁ k * F J₂ (-k)
  have hphysical : (∫ ξ, f ξ) = shellInverseFourierInterpolation m (packet8Coords y) := by
    have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure Pl) f
      ((2 * Real.pi)⁻¹) (hR := by positivity)
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv] at hscale
    calc
      _ = ((2 * Real.pi)^2)⁻¹ • ∫ ξ : Pl, f ((2 * Real.pi)⁻¹ • ξ) := by
        rw [hscale, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      _ = shellInverseFourierInterpolation m (packet8Coords y) := by
        unfold shellInverseFourierInterpolation
        rw [← Measure.volume_eq_prod, ← integral_nativeCoords']
        congr 1
        apply integral_congr_ae
        filter_upwards with ξ
        have hp : momentumPairing (packet8Coords ξ) (packet8Coords y) = inner ℝ ξ y := by
          simp [momentumPairing, packet8Coords_apply, PiLp.inner_apply, Fin.sum_univ_two,
            mul_comm]
        have he : 2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ ξ y) =
            momentumPairing (packet8Coords ξ) (packet8Coords y) := by
          rw [hp, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        simp only [f, hSpec, m, F, map_neg, smul_neg,
          ContinuousLinearEquiv.symm_apply_apply, real_inner_smul_left, he]
  have hy : P.chartTranspose (packet8Coords y) = s⁻¹ • (x (.inr 0) - x (.inr 1)) := by
    change P.chartTranspose (P.chartInvTranspose (s⁻¹ • (x (.inr 0) - x (.inr 1)))) = _
    exact P.chartTranspose_chartInvTranspose _
  change (∫ z : Pl, J₁ (z + y) * J₂ z) = _
  rw [hH, hInv, hphysical, packet7C3_shellInverseFourier_chart, hy]
  unfold shellInverseFourierInterpolation
  rw [← Measure.volume_eq_prod]
  simp only [Complex.real_smul, Complex.ofReal_inv, m, Function.comp_apply]
  rw [show (2 * Real.pi)^2 = 4 * Real.pi^2 by ring]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have hphase : momentumPairing p (s⁻¹ • (x (.inr 0) - x (.inr 1))) =
      GMT20Parameters.dot p (x (.inr 0) - x (.inr 1)) / s := by
    rw [momentumPairing, GMT20Parameters.dot, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hphase]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
