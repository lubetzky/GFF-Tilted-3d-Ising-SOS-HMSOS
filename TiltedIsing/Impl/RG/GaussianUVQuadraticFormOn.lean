-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTwoSourcePlane
import TiltedIsing.Impl.RG.GaussianUVQuadraticForm
import TiltedIsing.Impl.Reference.C3WardUVScalarModes
import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import Mathlib.MeasureTheory.Integral.Prod

/-! # UV quadratic form on the selected charts -/

public section

open MeasureTheory Filter TiltedIsing.Impl.Reference
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

/-- Fourier interchange with the spatial rescaling in the Ward test. -/
private theorem planeTest (s : ℝ) (hs : 0 < s) (K : Momentum → ℂ) (hK : Integrable K)
    (φ : Momentum → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹ * ∫ p,
      φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ) *
        (∫ z, K z * Complex.exp (-Complex.I * ((p.1*z.1+p.2*z.2 : ℝ) : ℂ))) =
      ∫ z, packet7C3WardUVPlaneTest s φ ((-s) • z) * K z := by
  let c := ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹
  let w (p : Momentum) := φ p * (Real.exp ((p.1^2+p.2^2)/4) : ℂ)
  let phase (p z : Momentum) :=
    Complex.exp (-Complex.I * ((p.1*z.1+p.2*z.2 : ℝ) : ℂ))
  let kernel (p z : Momentum) := (w p * K z) * phase p z
  have hw : Continuous w := by
    unfold w
    fun_prop
  have hwi : Integrable w :=
    hw.integrable_of_hasCompactSupport (hφc.mul_right (f' :=
      fun p : Momentum => (Real.exp ((p.1^2+p.2^2)/4) : ℂ)))
  have hp : Continuous (fun x : Momentum × Momentum => phase x.1 x.2) := by
    unfold phase
    fun_prop
  have hn (x : Momentum × Momentum) : ‖phase x.1 x.2‖ ≤ 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have hi : Integrable (Function.uncurry kernel) (volume.prod volume) :=
    (hwi.mul_prod hK).mul_bdd hp.aestronglyMeasurable (.of_forall hn)
  have hphase (z p : Momentum) :
      packet7C3WardUVFourierTest s φ p ((-s) • z) = w p * phase p z := by
    unfold packet7C3WardUVFourierTest w phase
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (p.1 * (-s*z.1) + p.2 * (-s*z.2))/s = -(p.1*z.1+p.2*z.2) by
      field_simp [hs.ne']
      ring]
    rw [Complex.ofReal_neg, mul_neg, neg_mul]
  calc
    _ = c * ∫ p, ∫ z, kernel p z := by
      apply congrArg (c * ·)
      apply integral_congr_ae
      filter_upwards with p
      change (w p * ∫ z, K z * phase p z) = ∫ z, kernel p z
      simp only [kernel, mul_assoc, integral_const_mul]
    _ = c * ∫ z, ∫ p, kernel p z := by rw [integral_integral_swap hi]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [packet7C3WardUVPlaneTest, mul_assoc, ← integral_mul_const]
      apply congrArg (c * ·)
      apply integral_congr_ae
      filter_upwards with p
      rw [hphase]
      exact mul_right_comm _ _ _

/-- A single coupling radius supplies the measured discs, cutoff passage and
the UV quadratic form in `SelectedTwoSourcePlane` on the selected run. -/
theorem selectedUVQuadraticForm {F : Family} {hF : Admissible F}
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
          Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 (uvPlaneForm d J))) :=
  selectedUVQuadraticForm_of_planeFourier (by
    intro K hK φ hφ hc
    simpa only [neg_one_smul] using planeTest 1 one_pos K hK φ hφ hc) P

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
