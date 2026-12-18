-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalSummation
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Actual Fourier transforms of rescaled external symbols

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. These helpers use the source Fourier integral and
uniform Gevrey coordinate jets of the rescaled profiles. The remaining
application is to the two actual symbols ζ_d and μζ_d.
-/

public section
open Classical MeasureTheory
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- An external symbol of amplitude `d^j` in a ball centered at `p`,
written in the rescaled coordinate of Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
@[expose] noncomputable def firstIntegrationRescaledSymbol (f : ℝ × ℝ → ℂ)
    (d : ℝ) (j : ℕ) (p k : ℝ × ℝ) : ℂ :=
  (d : ℂ)^j * f (d⁻¹ • (k-p))

/-- Momentum translation gives the source modulation factor. -/
theorem firstIntegrationInverse_shift (f : ℝ × ℝ → ℂ) (p x : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun k => f (k-p)) x =
      Complex.exp (Complex.I*(momentumPairing p x : ℂ)) *
        shellInverseFourierInterpolation f x := by
  let F : ℝ × ℝ → ℂ := fun k => f (k-p)*
    Complex.exp (Complex.I*(momentumPairing k x : ℂ))
  have ht := integral_add_right_eq_self F p (μ := (volume.prod volume))
  have he (k : ℝ × ℝ) : F (k+p) =
      Complex.exp (Complex.I*(momentumPairing p x : ℂ)) *
        (f k*Complex.exp (Complex.I*(momentumPairing k x : ℂ))) := by
    have hp : (Complex.I*(momentumPairing (k+p) x : ℂ)) =
        Complex.I*(momentumPairing k x : ℂ)+Complex.I*(momentumPairing p x : ℂ) := by
      simp only [momentumPairing,Prod.fst_add,Prod.snd_add]
      push_cast
      ring
    simp only [F,add_sub_cancel_right,hp,Complex.exp_add]
    ring
  simp_rw [he] at ht
  rw [integral_const_mul] at ht
  unfold shellInverseFourierInterpolation
  change _ = _
  rw [RCLike.real_smul_eq_coe_mul,RCLike.real_smul_eq_coe_mul]
  change _ * (∫ k, F k ∂(volume.prod volume)) = _
  rw [← ht]
  ring

/-- Exact scale and modulation of the actual inverse Fourier integral. -/
theorem firstIntegrationRescaledSymbol_inverse (f : ℝ × ℝ → ℂ)
    (d : ℝ) (hd : 0 < d) (j : ℕ) (p x : ℝ × ℝ) :
    shellInverseFourierInterpolation (firstIntegrationRescaledSymbol f d j p) x =
      Complex.exp (Complex.I*(momentumPairing p x : ℂ)) *
        ((d : ℂ)^(j+2)*shellInverseFourierInterpolation f (d • x)) := by
  change shellInverseFourierInterpolation
    (fun k => (fun q => (d : ℂ)^j * f (d⁻¹ • q)) (k-p)) x = _
  rw [firstIntegrationInverse_shift (fun q => (d : ℂ)^j * f (d⁻¹ • q)) p x,
    shellInverseFourierInterpolation_const_mul,
    shellInverseFourierInterpolation_rescale _ d hd]
  have he : (fun q : ℝ × ℝ => (d : ℂ) * f (d⁻¹ • (d • q))) =
      fun q => (d : ℂ)*f q := by
    funext q
    rw [inv_smul_smul₀ hd.ne']
  rw [he,shellInverseFourierInterpolation_const_mul]
  ring

/-- Uniform pointwise decay of an arbitrary family of rescaled Gevrey
symbols. Constants precede every family index, scale, center and amplitude
order. This is the analytic estimate at Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
theorem firstIntegrationRescaledSymbol_decay {ι : Type*}
    (f : ι → ℝ × ℝ → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i, Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hj : ∀ i q a b, ‖shellMultiPartial (f i) (a,b) q‖ ≤
      A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (i : ι) (d : ℝ), 0 < d →
      ∀ (j : ℕ) (p x : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (firstIntegrationRescaledSymbol (f i) d j p) x‖ ≤
        C*d^(j+2)*Real.exp (-c*Real.sqrt (d*momentumNorm x)) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := infrared_momentumPower_uniform_fourier_decay f hf hs hA hB hj 0 0
  have hb (i : ι) (w : ℝ × ℝ) :
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (f i) w‖ ≤ C*Real.exp (-c*Real.sqrt ‖w‖) := by
    simpa [infraredMomentumPower] using hbound i w
  refine ⟨((2*Real.pi)^2)⁻¹*C,c/Real.sqrt (2*Real.pi*Real.sqrt 2),
    by positivity,by positivity,?_⟩
  intro i d hd j p x
  rw [firstIntegrationRescaledSymbol_inverse _ d hd]
  have hphase : ‖Complex.exp (Complex.I*(momentumPairing p x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul,hphase,one_mul]
  exact infrared_scaledInverse_bound hC hc (hb i) d hd (j+2) x

end TiltedIsing.Impl.RG
