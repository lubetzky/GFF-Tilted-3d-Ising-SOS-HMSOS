-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjection
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import TiltedIsing.Impl.RG.JetKernelLowConvolution
import Mathlib.Tactic

/-! # The sampled folded projection on retained momenta -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ContDiff

/-- The signed projection difference localized to the receiver.
The multiplier is written in the signed white-leg momentum. -/
@[expose] noncomputable def preparedParentProjectionMultiplier
    (d : ℝ) (c v₀ v₁ : ℂ) (p : Momentum) : ℂ :=
  jetCircularSamplingCutoff d (-p) *
    preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum (-p))

/-- The two-leg Fourier representative of the same-input mark. Its
coefficients sample the entire signed difference together. -/
@[expose] noncomputable def preparedParentProjectionKernel
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) : JetKernel chartCellFermi :=
  let t := infraredScale D l
  let v := K.localReadout t
  preparedParentQuadraticRow fun w x =>
    shellInverseFourierInterpolation (preparedParentProjectionMultiplier (chartCellSamplingRadius D l)
      ((t : ℂ) * v.nu w) (v.slope w 0) (v.slope w 1)) (-rgIntegerDisplacement x)

private theorem projectionMultiplier_smooth (d : ℝ) (c v₀ v₁ : ℂ) :
    ContDiff ℝ ∞ (preparedParentProjectionMultiplier d c v₀ v₁) := by
  have hc : ContDiff ℝ ∞ (jetCircularSamplingCutoff d) :=
    (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
      (contDiff_id.const_smul _)
  have hp : ContDiff ℝ ∞ (fun p : Momentum =>
      preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum (-p))) := by
    let p₁ (q : Momentum) := (chartCellMomentum (-q)).1
    let p₂ (q : Momentum) := (chartCellMomentum (-q)).2
    have hp₁ : ContDiff ℝ ∞ p₁ := by unfold p₁ chartCellMomentum; fun_prop
    have hp₂ : ContDiff ℝ ∞ p₂ := by unfold p₂ chartCellMomentum; fun_prop
    have hPhase := ((Complex.ofRealCLM.contDiff.comp hp₁).mul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Momentum => Complex.I))).cexp
    have h₁ := Complex.ofRealCLM.contDiff.comp (hp₁.sub (Real.contDiff_sin.comp hp₁))
    have h₂ := Complex.ofRealCLM.contDiff.comp (hp₂.sub (Real.contDiff_sin.comp hp₂))
    exact hPhase.mul ((contDiff_const.mul h₁).add (contDiff_const.mul h₂))
  exact (hc.comp contDiff_neg).mul hp

private theorem projectionMultiplier_unitChart_zero {d : ℝ}
    (hd : 0 < d) (hπ : 2 * d < Real.pi) (c v₀ v₁ : ℂ)
    (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (preparedParentProjectionMultiplier d c v₀ v₁) x = 0 := by
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  change jetCircularSamplingCutoff d (-q) * _ = 0
  suffices h : jetCircularSamplingCutoff d (-q) = 0 by rw [h, zero_mul]
  by_contra hne
  have hq : ‖d⁻¹ • (-q)‖ ≤ 2 := by
    have hc : d⁻¹ • (-q) ∈ Function.support (fun u => (infraredExternalCutoffProfile u : ℂ)) :=
      hne
    simpa using infraredExternalCutoffProfile_support hc
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), norm_neg] at hq
  have hqd : ‖q‖ ≤ 2 * d := by
    simpa only [mul_comm] using (inv_mul_le_iff₀ hd).mp hq
  obtain ⟨i, hi⟩ := hx
  have hq₀ : Real.pi ≤ |2 * Real.pi * x i| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith only [mul_le_mul_of_nonneg_left hi (Real.pi_pos.le : 0 ≤ Real.pi)]
  have hqx : Real.pi ≤ ‖q‖ := by
    fin_cases i
    · exact hq₀.trans (norm_fst_le q)
    · exact hq₀.trans (norm_snd_le q)
  exact (not_le_of_gt hπ) (hqx.trans hqd)

private theorem projectionMultiplier_interpolation {d : ℝ} (hd : 0 < d)
    (hπ : 2 * d < Real.pi) (c v₀ v₁ : ℂ) (w : Fin 2)
    (q : Momentum) (hq : momentumNorm q ≤ d) :
    let G := preparedParentProjectionMultiplier d c v₀ v₁
    HasSum (fun x : Position => shellInverseFourierInterpolation G (-rgIntegerDisplacement x) *
      positionCharacter (-q) x)
      (preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum q)) := by
  intro G
  let p : ℂ := ⟨q.1, q.2⟩
  have hp : ‖p‖ ≤ d := by rw [← jetKernelOneStep_momentumNorm p]; exact hq
  let φ := JetLowFunction.planeWave d (jetWhiteLabel w) p hp
  have hwhite : jetLabelSign (jetWhiteLabel w) = -1 := by fin_cases w <;> rfl
  have hφ (x : Position) : φ.value (jetShellSite x) = positionCharacter (-q) x := by
    rw [φ.value_eq_integral_phase]
    simp [φ, p, JetLowFunction.planeWave, Complex.inner,
      Complex.mul_re, positionCharacter, jetShellSite, hwhite] <;> push_cast <;> ring
  have H := φ.smoothFilter_hasSum (by linarith) G
    (projectionMultiplier_smooth d c v₀ v₁) (projectionMultiplier_unitChart_zero hd hπ c v₀ v₁) 0
  have hval : G (jetSignedCoordinates (jetWhiteLabel w) p) =
      preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum q) := by
    have he : -(jetSignedCoordinates (jetWhiteLabel w) p) = q := by
      simp [jetSignedCoordinates, hwhite, p]
    unfold G preparedParentProjectionMultiplier
    rw [he]
    have hnorm := (jetSignedCoordinates_norm_le (jetWhiteLabel w) p).trans hp
    rw [← norm_neg, he] at hnorm
    have hsmall : ‖d⁻¹ • q‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      exact (inv_mul_le_iff₀ hd).mpr (by simpa only [mul_one] using hnorm)
    simp [jetCircularSamplingCutoff, infraredExternalCutoffProfile_one _ hsmall]
  have hsum : HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation G ((0 : ℝ) - y 0, (0 : ℝ) - y 1) *
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ))
      (preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum q)) := by
    simpa [φ, JetLowFunction.planeWave, hval] using H
  let e := finTwoArrowEquiv ℤ
  apply e.hasSum_iff.mp
  refine hsum.congr_fun (fun y => ?_)
  change shellInverseFourierInterpolation G (-rgIntegerDisplacement (e y)) *
    positionCharacter (-q) (e y) = _
  rw [← hφ]
  simp [e, finTwoArrowEquiv, rgIntegerDisplacement, jetShellSite]

/-- The Fourier representative has the signed same-input projection
symbol at every retained momentum on the receiver plateau. -/
theorem preparedParentProjectionKernel_symbol (D : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) (w : Fin 2) (q : Momentum)
    (hq : momentumNorm q ≤ chartCellSamplingRadius D l) :
    let t := infraredScale D l
    let v := K.localReadout t
    (preparedParentProjectionKernel D l K).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      preparedParentFoldedProjectionSymbol ((t : ℂ) * v.nu w) (v.slope w 0) (v.slope w 1)
        (chartCellMomentum q) := by
  intro t v
  rw [preparedParentProjectionKernel, preparedParentQuadraticRow_symbol]
  exact (projectionMultiplier_interpolation (chartCellSamplingRadius_pos D l)
    (chartCellSampler_valid D l) ((t : ℂ) * v.nu w) (v.slope w 0) (v.slope w 1) w q hq).tsum_eq

end TiltedIsing.Impl.Reference.GMT17Printed
