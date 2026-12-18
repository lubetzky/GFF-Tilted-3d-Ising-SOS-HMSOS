-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVTestedPlaneLimit
public import TiltedIsing.Impl.RG.GaussianUVPlaneCoordinates
public import TiltedIsing.Impl.RG.GaussianUVSelectedDiscsFromTransport
import Mathlib.Tactic

/-! # The full two-source ultraviolet quadratic form -/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

private theorem labelled_test_eq_momentum_of_fourier {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) (a b : Bool) (X Y : Profile)
    (hFourier :
      let P := packet7C3Parameters D
      let φ (p : Momentum) := packet8ProfileFourier X (-(P.chart p)) *
        packet8ProfileFourier Y (P.chart p)
      ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹ * (∫ p,
        φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ) *
          (∫ z, kernel d a b z * Complex.exp (-Complex.I * ((p.1*z.1+p.2*z.2 : ℝ) : ℂ)))) =
        ∫ z, packet7C3WardUVPlaneTest 1 φ (-z) * kernel d a b z) :
    let φ (p : Momentum) := packet8ProfileFourier X (-((packet7C3Parameters D).chart p)) *
      packet8ProfileFourier Y ((packet7C3Parameters D).chart p)
    calibration D g a b * (∫ z, kernel d a b z * packet7C3WardUVPlaneTest 1 φ (-z)) =
      (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹ *
        ∫ k, packet8ProfileFourier X (-k) * packet8ProfileFourier Y k * multiplier d a b k := by
  intro φ
  let P := packet7C3Parameters D
  let I (p : Momentum) := ∫ z, kernel d a b z *
    Complex.exp (-Complex.I * ((p.1*z.1+p.2*z.2 : ℝ) : ℂ))
  have hCoord := packet8UV_chart_integral D
    (fun k => packet8ProfileFourier X (-k) * packet8ProfileFourier Y k * multiplier d a b k)
  rw [← hCoord, show (2 * Real.pi)^2 = 4 * Real.pi^2 by ring]
  have hm (p : Momentum) :
      multiplier d a b (P.chart p) = calibration D g a b *
        (I p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ)) := by
    unfold multiplier packet8WardGaussian
    rw [show (packet7C3Parameters D).chartInv (P.chart p) = p from P.chartInv_chart p]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg]
    unfold I
    ring_nf
  have hInt (p : Momentum) :
      packet8ProfileFourier X (-((packet7C3Parameters D).chart p)) *
        packet8ProfileFourier Y ((packet7C3Parameters D).chart p) *
        multiplier d a b ((packet7C3Parameters D).chart p) =
      calibration D g a b * (φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ) * I p) := by
    change φ p * multiplier d a b (P.chart p) = _
    rw [hm]
    ring
  simp_rw [hInt]
  rw [integral_const_mul, mul_left_comm]
  dsimp only [I]
  rw [hFourier]
  congr 1
  exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

section

variable (hFourier : ∀ (K : Momentum → ℂ), Integrable K →
      ∀ φ : Momentum → ℂ, Continuous φ → HasCompactSupport φ →
        ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹ * ∫ p,
          φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ) *
            (∫ z, K z * Complex.exp (-Complex.I * ((p.1*z.1+p.2*z.2 : ℝ) : ℂ))) =
          ∫ z, packet7C3WardUVPlaneTest 1 φ (-z) * K z)

include hFourier

/-- The supported UV profiles converge in the quadratic-form expression
given the Fourier interchange for an integrable kernel. -/
theorem packet8UV_supported_quadraticForm_of_planeFourier
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    {J : Fin 2 → Bool → Profile} {cap : ℝ} (hJ : Packet9FourierSupportedIn cap J)
    (hCut : ∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
      (𝓝 (packet9UVScalarAt D g J L))) :
    (∀ a b, Integrable fun k => packet8ProfileFourier (J 0 a) (-k) *
      packet8ProfileFourier (J 1 b) k * multiplier d a b k) ∧
    (∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
      (𝓝 (packet9UVScalarAt D g J L))) ∧
    Tendsto (packet9UVScalarDFLim D g J) atTop
      (𝓝 (∑ a : Bool, ∑ b : Bool, (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹ *
        ∫ k, packet8ProfileFourier (J 0 a) (-k) * packet8ProfileFourier (J 1 b) k * multiplier d a b k)) := by
  refine ⟨packet8UV_profileProduct_multiplier_integrable d hJ, hCut, ?_⟩
  apply derivativeFirstPeriod_of_chiralityLimits
  · exact hCut.mono fun _ h => by simpa only [packet9UVScalarDFLim, h.limUnder_eq] using h
  · intro a b
    obtain ⟨hφ, hc⟩ := packet8UV_chart_profileProduct_compact D hJ a b
    filter_upwards [eventually_ge_atTop (1 : ℝ), (cofinal D).1] with L hL hSize
    have hh := packet8UV_finite_tendsto_cellSum d hL hSize a b (J 0 a) (J 1 b) hφ hc
    let f := finite D g (labels a b (J 0 a) (J 1 b)) L
    change Tendsto f atTop (𝓝 (atTop.limUnder f))
    rw [show atTop.limUnder f = _ from hh.limUnder_eq]
    exact hh
  · intro a b
    obtain ⟨hφ, hc⟩ := packet8UV_chart_profileProduct_compact D hJ a b
    have hf := hFourier (kernel d a b) ((packet8UVYMoment_of_measuredDisc d a b).2.1) _ hφ hc
    have hEq := labelled_test_eq_momentum_of_fourier d a b (J 0 a) (J 1 b) hf
    rw [← hEq]
    exact packet8UV_labelled_period_tendsto_testedKernel d a b (J 0 a) (J 1 b) hφ hc

/-- On the selected run the same radius supplies discs, cutoff interchange
and the signed UV quadratic form for every supported profile list,
given the plane Fourier interchange. -/
theorem selectedUVQuadraticForm_of_planeFourier {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      Nonempty (Disc D g) ∧
      (∀ (d : Disc D g) (J : Fin 2 → Bool → Profile) {cap : ℝ},
        Packet9FourierSupportedIn cap J →
          (∀ a b, Integrable fun k => packet8ProfileFourier (J 0 a) (-k) *
            packet8ProfileFourier (J 1 b) k * multiplier d a b k) ∧
          (∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
            (𝓝 (packet9UVScalarAt D g J L))) ∧
          Tendsto (packet9UVScalarDFLim D g J) atTop
            (𝓝 (∑ a : Bool, ∑ b : Bool, (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹ *
              ∫ k, packet8ProfileFourier (J 0 a) (-k) * packet8ProfileFourier (J 1 b) k *
                multiplier d a b k))) := by
  obtain ⟨R, hR, h⟩ := selectedUVDiscs P
  refine ⟨R, hR, fun i g hg => ⟨(h i g hg).1, ?_⟩⟩
  intro d J cap hJ
  exact packet8UV_supported_quadraticForm_of_planeFourier hFourier d hJ ((h i g hg).2 J hJ)

end

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
