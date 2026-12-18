/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Released under Apache 2.0 license as described in the file LICENSE of the source repository.
Ported from https://github.com/amelieloher/hoermander-rothschild-stein @ f589d78,
Hormander/A/Scale/Duality.lean (Apache-2.0).
Adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

open MeasureTheory FourierTransform
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem besselPairing_eq_integral (s : ℝ)
    (v : BesselPotentialSpace Plane ℂ (-s) 2) (φ : 𝓢(Plane, ℂ)) :
    Integrable (fun p ↦ (𝓕 v.toLp) p * Complex.ofReal ((1 + ‖p‖ ^ 2) ^ (s / 2)) * (𝓕⁻ φ) p) ∧
      v.toDistr φ = ∫ p, (𝓕 v.toLp) p * Complex.ofReal ((1 + ‖p‖ ^ 2) ^ (s / 2)) * (𝓕⁻ φ) p := by
  let weight : Plane → ℂ := fun p ↦ ((1 + ‖p‖ ^ 2) ^ (s / 2) : ℝ)
  have hw : weight.HasTemperateGrowth := by
    exact Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (s / 2))
  let g : 𝓢(Plane, ℂ) := SchwartzMap.smulLeftCLM ℂ weight (𝓕⁻ φ)
  have hg (p : Plane) : g p = weight p * (𝓕⁻ φ) p := by
    simp [g, SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]
  constructor
  · have H : Integrable (fun p ↦ (𝓕 v.toLp) p * g p) :=
      (Lp.memLp (𝓕 v.toLp)).integrable_mul (g.memLp 2 volume)
    simpa only [hg, weight, mul_assoc] using H
  · calc
      v.toDistr φ = (𝓕 v.toDistr) (𝓕⁻ φ) := by
        rw [TemperedDistribution.fourier_apply, fourier_fourierInv_eq]
      _ = Lp.toTemperedDistribution (𝓕 v.toLp) g := by
        have h := BesselPotentialSpace.besselPotential_neg_toLp_eq (f := v)
        change TemperedDistribution.besselPotential Plane ℂ (-(-s)) v.toLp = v.toDistr at h
        rw [← h, neg_neg, TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
          Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.smulLeftCLM_apply_apply]
      _ = _ := by
        rw [Lp.toTemperedDistribution_apply]
        congr 1
        funext p
        rw [hg, smul_eq_mul]
        dsimp only [weight]
        ring

public section

/-- Bilinear pairing at a modulated real test, adapted from
`Hormander.A.pairing_eq_integral`. The inverse Fourier transform of the modulated test
evaluates at the difference of frequencies. -/
theorem hsLocS2_pairing_eq_integral (s : ℝ) (v : BesselPotentialSpace Plane ℂ (-s) 2)
    {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (ξ : Plane) :
    ∃ φ : 𝓢(Plane, ℂ),
      (∀ x, φ x = (θ x : ℂ) * Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫)) * Complex.I)) ∧
      Integrable (fun p ↦ (𝓕 v.toLp) p * Complex.ofReal ((1 + ‖p‖ ^ 2) ^ (s / 2)) *
        (𝓕 (fun x ↦ (θ x : ℂ))) (ξ - p)) ∧
      v.toDistr φ = ∫ p, (𝓕 v.toLp) p * Complex.ofReal ((1 + ‖p‖ ^ 2) ^ (s / 2)) *
        (𝓕 (fun x ↦ (θ x : ℂ))) (ξ - p) := by
  let f : Plane → ℂ :=
    fun x ↦ (θ x : ℂ) * Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫)) * Complex.I)
  have hfc : HasCompactSupport f := by
    have hc' := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact hc'.mul_right (f' := fun x ↦ Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫)) * Complex.I))
  have hf : ContDiff ℝ ∞ f := by
    have hi : ContDiff ℝ ∞ (fun x : Plane ↦ ⟪x, ξ⟫) :=
      (innerSLFlip ℝ ξ).contDiff
    have hθc : ContDiff ℝ ∞ (fun x ↦ (θ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hθ
    have hphase : ContDiff ℝ ∞ (fun x : Plane ↦ ((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)
    change ContDiff ℝ ∞ (fun x ↦ (θ x : ℂ) * Complex.exp
      (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I))
    exact hθc.mul ((hphase.mul contDiff_const).cexp)
  let φ := hfc.toSchwartzMap hf
  refine ⟨φ, fun x ↦ rfl, ?_⟩
  have hφ (p : Plane) : (𝓕⁻ φ) p = (𝓕 (fun x ↦ (θ x : ℂ))) (ξ - p) := by
    change ((𝓕⁻ φ : 𝓢(Plane, ℂ)) : Plane → ℂ) p = _
    rw [SchwartzMap.fourierInv_coe]
    change (𝓕⁻ f) p = _
    rw [Real.fourierInv_eq', Real.fourier_eq']
    congr 1
    funext x
    simp only [f, smul_eq_mul, inner_sub_right]
    rw [mul_comm (θ x : ℂ) (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simpa only [hφ] using besselPairing_eq_integral s v φ

end
end TiltedIsing.V2
