-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceRunBilinear
import TiltedIsing.Impl.RG.WardTestExistence
import Mathlib.Analysis.Fourier.Convolution

/-! # Fourier testing of anchored labelled reference shell measures -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

noncomputable section

local notation "Plane" => ReferenceSamplingPlane

private theorem integral_nativeCoords (f : (ℝ × ℝ) → ℂ) :
    (∫ x : Plane, f (packet8Coords x)) = ∫ k, f k := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact he.integral_comp' (g := f)

private theorem anchoredPair_test
    (μ : Measure Plane) [SigmaFinite μ] {f : Plane → ℂ} (hf : Integrable f μ)
    {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(Plane, ℂ)}
    (ht : Packet8WardTestProfiles U ψ J₁ J₂) :
    (∫ x, f x * (∫ z, J₁ (z + x) * J₂ z) ∂μ) =
      packet8PlanePairing ψ (fun k =>
        VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ Plane) f
          ((2 * Real.pi)⁻¹ • packet8Coords.symm k)) := by
  let Jneg := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : Plane ≃L[ℝ] Plane) J₁
  let B := ContinuousLinearMap.mul ℂ ℂ
  let H := SchwartzMap.convolution B J₂ Jneg
  let G := 𝓕 H
  have hH (x : Plane) : H (-x) = ∫ z, J₁ (z + x) * J₂ z := by
    rw [SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    have hz : -(-x - z) = z + x := by abel
    change J₂ z * J₁ (-(-x - z)) = _
    rw [hz, mul_comm]
  have hG (ξ : Plane) :
      G ξ = (𝓕 (J₂ : Plane → ℂ)) ξ * (𝓕 (J₁ : Plane → ℂ)) (-ξ) := by
    change 𝓕 (SchwartzMap.convolution B J₂ Jneg) ξ = _
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    simp only [SchwartzMap.fourier_coe]
    change _ * (𝓕 ((J₁ : Plane → ℂ) ∘ (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane))) ξ = _
    rw [Real.fourier_comp_linearIsometry]
    rfl
  have hInv (x : Plane) : 𝓕 (G : Plane → ℂ) x = H (-x) := by
    calc
      𝓕 (G : Plane → ℂ) x = 𝓕⁻ (G : Plane → ℂ) (-x) := by
        rw [Real.fourierInv_eq_fourier_neg, neg_neg]
      _ = H (-x) := by
        rw [← SchwartzMap.fourierInv_coe]
        simp [G]
  let M := VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ Plane) f
  have hswap : (∫ ξ, M ξ * G ξ) = ∫ x, f x * H (-x) ∂μ := by
    have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ Plane) (ν := volume) Real.continuous_fourierChar continuous_inner hf G.integrable
    change (∫ ξ, M ξ * G ξ) =
      ∫ x, f x * (VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ Plane).flip (G : Plane → ℂ) x) ∂μ at hs
    rw [hs]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    rw [← hInv]
    simp only [Real.fourier_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
      innerₗ_apply_apply, real_inner_comm]
  have hk (k : ℝ × ℝ) :
      G ((2 * Real.pi)⁻¹ • packet8Coords.symm k) = (ψ k : ℂ) := by
    have h₁ := ht.2.2.2.1 k
    change (𝓕 (J₁ : Plane → ℂ)) ((2 * Real.pi)⁻¹ • packet8Coords.symm (-k)) =
      (ψ k : ℂ) at h₁
    rw [map_neg, smul_neg] at h₁
    rw [hG, h₁]
    by_cases hs : k ∈ Function.support ψ
    · obtain ⟨N, _, hN, h₂⟩ := ht.2.2.2.2.1
      have hval := h₂ k (hN (subset_closure hs))
      change (𝓕 (J₂ : Plane → ℂ)) ((2 * Real.pi)⁻¹ • packet8Coords.symm k) = 1 at hval
      rw [hval, one_mul]
    · have hz : ψ k = 0 := Function.notMem_support.mp hs
      simp [hz]
  simp_rw [← hH]
  rw [← hswap]
  unfold packet8PlanePairing
  rw [← integral_nativeCoords]
  let F : Plane → ℂ := fun ξ => M ξ * G ξ
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane) F
    ((2 * Real.pi)⁻¹) (hR := by positivity)
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv] at hscale
  simp only [Complex.real_smul] at hscale
  have hnorm : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    (∫ ξ, M ξ * G ξ) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ∫ ξ, F ((2 * Real.pi)⁻¹ • ξ) := by
      rw [hscale]
      exact (inv_mul_cancel_left₀ hnorm _).symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      have h := hk (packet8Coords ξ)
      rw [ContinuousLinearEquiv.symm_apply_apply] at h
      change M ((2 * Real.pi)⁻¹ • ξ) * G ((2 * Real.pi)⁻¹ • ξ) =
        (ψ (packet8Coords ξ) : ℂ) * M ((2 * Real.pi)⁻¹ • ξ)
      rw [h, mul_comm]

/-- An anchored spatial representation of the labelled shells gives their continuous tested
momentum multipliers. The second source is at the free translation point. -/
theorem packet8PlaneShellMultiplierLabelled_of_anchored
    {D : AdaptedInfraredCutoffData} {g : ℝ} {U : Set (ℝ × ℝ)}
    (μ : ℕ → Bool → Bool → Measure Plane) [∀ j a b, SigmaFinite (μ j a b)]
    (f : ℕ → Bool → Bool → Plane → ℂ)
    (hf : ∀ j a b, Integrable (f j a b) (μ j a b))
    (hSpatial : ∀ j a b ψ J₁ J₂, Packet8WardTestProfiles U ψ J₁ J₂ →
      packet9PlaneShell D g (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j =
        ∫ x, f j a b x * (∫ z, J₁ (z + x) * J₂ z) ∂(μ j a b)) :
    let Dl := fun j a b (k : ℝ × ℝ) =>
      VectorFourier.fourierIntegral Real.fourierChar (μ j a b)
        (innerₗ Plane) (f j a b) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ![k.1, k.2])
    Packet8PlaneShellMultiplierLabelled D g U Dl := by
  refine ⟨?_, ?_⟩
  · intro j a b
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (hf j a b)).comp
      (packet8Coords.symm.continuous.const_smul ((2 * Real.pi)⁻¹))
  · intro j a b ψ J₁ J₂ ht
    rw [hSpatial j a b ψ J₁ J₂ ht]
    exact anchoredPair_test (μ j a b) (hf j a b) ht

end

end TiltedIsing.Impl.RG.Weak51
