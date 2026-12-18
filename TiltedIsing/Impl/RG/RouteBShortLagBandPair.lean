-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagGroupedH3
import TiltedIsing.Impl.RG.RouteBReferencePairSpectrum
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestLinear

/-! # The band-limited pair test of finite scalar measures -/

public section

open MeasureTheory Set TiltedIsing.Impl.Height
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

private theorem pairKernel_eq_fourierPhase (a b : 𝓢(Pl, ℂ)) (y : Pl) :
    let φ (ξ : Pl) := 𝓕 (a : Pl → ℂ) ξ * 𝓕 (b : Pl → ℂ) (-ξ)
    (∫ z : Pl, a (z + y) * b z) =
      ∫ ξ, φ ξ * packet8ForwardPhase ((-(2 * Real.pi)) • ξ) y := by
  intro φ
  let neg : Pl ≃L[ℝ] Pl := ContinuousLinearEquiv.neg ℝ
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) b
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ neg a)
  have hH : (∫ z : Pl, a (z + y) * b z) = H (-y) := by
    rw [SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    change _ = b z * a (-(-y-z))
    rw [show -(-y-z) = z+y by abel, mul_comm]
  have hSpec (ξ : Pl) : 𝓕 (H : Pl → ℂ) (-ξ) = φ ξ := by
    unfold H
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply]
    simp only [SchwartzMap.fourier_coe]
    change _ * (𝓕 ((a : Pl → ℂ) ∘ (LinearIsometryEquiv.neg ℝ : Pl ≃ₗᵢ[ℝ] Pl))) (-ξ) = _
    rw [Real.fourier_comp_linearIsometry]
    change _ * 𝓕 (a : Pl → ℂ) (-(-ξ)) = _
    rw [neg_neg, mul_comm]
  rw [hH, ← show 𝓕⁻ (𝓕 (H : Pl → ℂ)) = (H : Pl → ℂ) by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
    simp, Real.fourierInv_eq_fourier_comp_neg, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [packet8ForwardPhase, hSpec,
    inner_neg_right, real_inner_smul_left, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private theorem scaledFrequency_mem_reflectedBall {ξ : Pl} {r : ℝ}
    (hξ : ξ ∈ packet9BandBall r) :
    let q : Pl := (-(2 * Real.pi)) • ξ
    ∃ p : Pl, p ∈ Metric.ball 0 r ∧
      (WithLp.toLp 2 ![(packet8Refl p).1,(packet8Refl p).2] : Pl) = q := by
  intro q
  let p := packet8ReflInv (packet8Coords q)
  have hp : ‖p‖ = ‖q‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [p, packet8ReflInv_apply_zero, packet8ReflInv_apply_one, packet8Coords_apply,
      Fin.sum_univ_two]
  have hξ' := mem_ball_zero_iff.mp hξ
  have hball : p ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, hp, show q = (-(2 * Real.pi)) • ξ from rfl,
      norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hξ'
  have hq : (WithLp.toLp 2 ![(packet8Coords q).1,(packet8Coords q).2] : Pl) = q := by
    ext k
    fin_cases k <;> rfl
  exact ⟨p, hball, by simp only [p, packet8Refl_packet8ReflInv, hq]⟩

/-- The two anchored profile reads agree when the displacement transforms
agree on the momentum ball corresponding to the profile band. -/
theorem routeB_bandPair_eq_of_fourier
    (D : AdaptedInfraredCutoffData) (r : ℝ) (a b : 𝓢(Pl, ℂ))
    (ha : HasCompactSupport (𝓕 (a : Pl → ℂ)))
    (hband : tsupport (𝓕 (a : Pl → ℂ)) ⊆ packet9BandBall r)
    (μ ν : VectorMeasure (Pos 0 2) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hEq : ∀ p : Pl, p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : Pl := WithLp.toLp 2 ![k.1,k.2]
      (∫ᵛ x, packet8ForwardPhase q (displacement D x) ∂[Bmul; μ]) =
        ∫ᵛ x, packet8ForwardPhase q (displacement D x) ∂[Bmul; ν]) :
    (∫ᵛ x, (∫ z : Pl, a (z + displacement D x) * b z) ∂[Bmul; μ]) =
      ∫ᵛ x, (∫ z : Pl, a (z + displacement D x) * b z) ∂[Bmul; ν] := by
  let φ (ξ : Pl) := 𝓕 (a : Pl → ℂ) ξ * 𝓕 (b : Pl → ℂ) (-ξ)
  let K := tsupport (𝓕 (a : Pl → ℂ))
  let m := (volume : Measure Pl).restrict K
  let : IsFiniteMeasure m := ⟨by simpa only [m, Measure.restrict_apply_univ] using
    ha.isCompact.measure_lt_top⟩
  let q (ξ : Pl) := (-(2 * Real.pi)) • ξ
  let phase (ξ : Pl) (x : Pos 0 2) := packet8ForwardPhase (q ξ) (displacement D x)
  let f (p : Pl × Pos 0 2) := φ p.1 * phase p.1 p.2
  have hφ : Continuous φ := by
    simp only [φ, ← SchwartzMap.fourier_coe]
    exact (𝓕 a).continuous.mul ((𝓕 b).continuous.comp continuous_neg)
  have hphase : Continuous (Function.uncurry phase) := by
    unfold Function.uncurry phase q packet8ForwardPhase
    have hd : Continuous (displacement D) := by
      unfold displacement physical
      fun_prop
    fun_prop
  have hf : Measurable f := (hφ.measurable.comp measurable_fst).mul hphase.measurable
  obtain ⟨C, hC⟩ := ha.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have hzero (ξ : Pl) (hξ : ξ ∉ K) : φ ξ = 0 := by
    simp [φ, image_eq_zero_of_notMem_tsupport hξ]
  have hBound (p : Pl × Pos 0 2) : ‖f p‖ ≤ max C 0 := by
    change ‖φ p.1 * phase p.1 p.2‖ ≤ _
    rw [norm_mul, norm_forwardPhase, mul_one]
    by_cases hp : p.1 ∈ K
    · exact (hC _ hp).trans (le_max_left ..)
    · rw [hzero _ hp, norm_zero]
      exact le_max_right ..
  have hCorr (x : Pos 0 2) :
      (∫ z : Pl, a (z + displacement D x) * b z) = ∫ ξ, f (ξ,x) ∂m := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ => by
      change φ ξ * phase ξ x = 0
      rw [hzero ξ hξ, zero_mul])]
    exact pairKernel_eq_fourierPhase a b (displacement D x)
  simp_rw [hCorr]
  rw [← integral_vectorIntegral_swap m μ f hf _ hBound,
    ← integral_vectorIntegral_swap m ν f hf _ hBound]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ha.isCompact.measurableSet] with ξ hξ
  have hinner (η : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure η.variation] :
      (∫ᵛ x, f (ξ,x) ∂[Bmul; η]) =
        φ ξ * ∫ᵛ x, phase ξ x ∂[Bmul; η] := by
    have hm : Measurable (phase ξ) :=
      (continuous_forwardPhase (q ξ)).measurable.comp (measurable_displacement D)
    have hi : η.Integrable (phase ξ) := Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_forwardPhase _ _).le)
    exact referenceUV_pair_const_mul η (phase ξ) hi (φ ξ)
  rw [hinner μ, hinner ν]
  apply congrArg (φ ξ * ·)
  obtain ⟨p, hp, he⟩ := scaledFrequency_mem_reflectedBall (hband hξ)
  have h := hEq p hp
  change (∫ᵛ x, packet8ForwardPhase _ (displacement D x) ∂[Bmul; μ]) =
      ∫ᵛ x, packet8ForwardPhase _ (displacement D x) ∂[Bmul; ν] at h
  rw [he] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
