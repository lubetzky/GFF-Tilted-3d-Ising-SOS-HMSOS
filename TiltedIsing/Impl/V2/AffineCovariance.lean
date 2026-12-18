-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFullReduction
import TiltedIsing.Impl.V2.AffineError
import TiltedIsing.Impl.RG.HeightCovarianceGlue
import TiltedIsing.Impl.RG.HeightCurrentGaussian
import Mathlib.Tactic

public section

namespace TiltedIsing.V2

open MeasureTheory Filter Topology
open scoped SchwartzMap ENNReal
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer

private theorem integral_mul_norm_le_sqrt_moments {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {u v : Ω → ℝ}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ‖∫ M, u M * v M ∂P‖ ≤
      Real.sqrt (∫ M, u M ^ 2 ∂P) * Real.sqrt (∫ M, v M ^ 2 ∂P) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun x => norm_nonneg (u x)) (ae_of_all P fun x => norm_nonneg (v x))
    (by simpa using hu.norm) (by simpa using hv.norm)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using h

private theorem tendsto_integral_product_of_square_error {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {u v : ℕ+ → Ω → ℝ} {b : ℝ}
    (hu : ∀ k, MemLp (u k) 2 P) (hv : ∀ k, MemLp (v k) 2 P)
    (hU : Tendsto (fun k => ∫ M, (u k M) ^ 2 ∂P) atTop (𝓝 0))
    (hV : Tendsto (fun k => ∫ M, (v k M) ^ 2 ∂P) atTop (𝓝 b)) :
    Tendsto (fun k => ∫ M, u k M * v k M ∂P) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hU).mul
    (Real.continuous_sqrt.continuousAt.tendsto.comp hV)
  simp only [Real.sqrt_zero, zero_mul] at h
  exact squeeze_zero_norm (fun k => integral_mul_norm_le_sqrt_moments (hu k) (hv k)) h

private theorem affine_square_error_tendsto {E : ℕ+ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h0 : ∀ k, 0 ≤ E k)
    (he : ∀ k : ℕ+, E k ≤ B * ((Real.log (3 + (k : ℝ)) + 1) / (k : ℝ) ^ 2)) :
    Tendsto E atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hinv : Tendsto (fun k : ℕ+ => 4 * B * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hk).const_mul (4 * B)
  refine squeeze_zero h0 (fun k => (he k).trans ?_) hinv
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  have hk0 : (0 : ℝ) < k := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < 3 + (k : ℝ) by positivity)
  have hlog : Real.log (3 + (k : ℝ)) + 1 ≤ 4 * (k : ℝ) := by linarith
  calc
    _ ≤ B * (4 * (k : ℝ) / (k : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- Transfer the cell covariance to affine interpolation on all real Schwartz tests
of integral zero, as in Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem affineCovariancePackageV2_1 : AffineCovariancePackageV2_1 := by
  intro ν a A hm hc
  refine ⟨fun k f _ => ae_of_all _ (affinePairingV2_1_integrable ν k f), ?_⟩
  intro f g hf hg
  let P := (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))
  let F (k : ℕ+) (M : PlaneHoneycombMatching) := testPairing P k f (matchingHeight M)
  let G (k : ℕ+) (M : PlaneHoneycombMatching) := testPairing P k g (matchingHeight M)
  let U (k : ℕ+) (M : PlaneHoneycombMatching) := affinePairingV2_1 ν k f M - F k M
  let V (k : ℕ+) (M : PlaneHoneycombMatching) := affinePairingV2_1 ν k g M - G k M
  have hmap : P = ν.measure.map matchingHeight := hmsosDiagonalHeightLaw_toMeasure ν
  have hmeas (k : ℕ+) (j : _) :
      Measurable (testPairing P k j) :=
    TiltedIsing.Impl.RG.Weak51.packet10_heightPairing_measurable P k j
  have hF : ∀ k, MemLp (F k) 2 ν.measure := by
    intro k
    have h := ((hc.2.1 f f hf hf).1 k).1
    change MemLp (testPairing P k f) 2 P at h
    rw [hmap] at h
    exact h.comp_of_map measurable_matchingHeightField.aemeasurable
  have hG : ∀ k, MemLp (G k) 2 ν.measure := by
    intro k
    have h := ((hc.2.1 g g hg hg).1 k).1
    change MemLp (testPairing P k g) 2 P at h
    rw [hmap] at h
    exact h.comp_of_map measurable_matchingHeightField.aemeasurable
  obtain ⟨B, hB, hU⟩ := affinePairingV2_1_meanSquare_error ν hm f
  obtain ⟨C, hC, hV⟩ := affinePairingV2_1_meanSquare_error ν hm g
  have hUL : ∀ k, MemLp (U k) 2 ν.measure := fun k => (hU k).1
  have hVL : ∀ k, MemLp (V k) 2 ν.measure := fun k => (hV k).1
  have hUT : Tendsto (fun k => ∫ M, (U k M) ^ 2 ∂ν.measure) atTop (𝓝 0) :=
    affine_square_error_tendsto hB (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hU k).2)
  have hVT : Tendsto (fun k => ∫ M, (V k M) ^ 2 ∂ν.measure) atTop (𝓝 0) :=
    affine_square_error_tendsto hC (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hV k).2)
  have hFG (k : ℕ+) (f' g' : _) :
      (∫ M, testPairing P k f' (matchingHeight M) * testPairing P k g' (matchingHeight M)
        ∂ν.measure) = ∫ h, testPairing P k f' h * testPairing P k g' h ∂P := by
    conv_rhs => rw [hmap]
    exact (integral_map measurable_matchingHeightField.aemeasurable
      ((hmeas k f').mul (hmeas k g')).aestronglyMeasurable).symm
  have hFT : Tendsto (fun k => ∫ M, (F k M) ^ 2 ∂ν.measure) atTop
      (𝓝 (diagonalHeightFourierCovariance a A f f).re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hc.2.1 f f hf hf).2
    simpa only [F, Function.comp_def, Complex.ofReal_re, pow_two, hFG] using h
  have hGT : Tendsto (fun k => ∫ M, (G k M) ^ 2 ∂ν.measure) atTop
      (𝓝 (diagonalHeightFourierCovariance a A g g).re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hc.2.1 g g hg hg).2
    simpa only [G, Function.comp_def, Complex.ofReal_re, pow_two, hFG] using h
  have hUG := tendsto_integral_product_of_square_error ν.measure hUL hG hUT hGT
  have hVF := tendsto_integral_product_of_square_error ν.measure hVL hF hVT hFT
  have hUV := tendsto_integral_product_of_square_error ν.measure hUL hVL hUT hVT
  have hX (k : ℕ+) (M : PlaneHoneycombMatching) :
      affinePairingV2_1 ν k f M = F k M + U k M := by dsimp [U]; ring
  have hY (k : ℕ+) (M : PlaneHoneycombMatching) :
      affinePairingV2_1 ν k g M = G k M + V k M := by dsimp [V]; ring
  have hXlp (k : ℕ+) : MemLp (affinePairingV2_1 ν k f) 2 ν.measure :=
    MemLp.ae_eq (ae_of_all _ (fun M => (hX k M).symm)) ((hF k).add (hUL k))
  have hYlp (k : ℕ+) : MemLp (affinePairingV2_1 ν k g) 2 ν.measure :=
    MemLp.ae_eq (ae_of_all _ (fun M => (hY k M).symm)) ((hG k).add (hVL k))
  refine ⟨fun k => ⟨hXlp k, (hXlp k).integrable_mul (hYlp k)⟩, ?_⟩
  have hcell : Tendsto (fun k => Complex.ofReal (∫ M, F k M * G k M ∂ν.measure)) atTop
      (𝓝 (diagonalHeightFourierCovariance a A f g)) := by
    simpa only [F, G, hFG] using (hc.2.1 f g hf hg).2
  have hdiff := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hUG.add hVF).add hUV)
  simp only [add_zero, Complex.ofReal_zero] at hdiff
  have htotal := hcell.add hdiff
  rw [add_zero] at htotal
  refine htotal.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply, ← Complex.ofReal_add]
  congr 1
  have heq (M : PlaneHoneycombMatching) :
      affinePairingV2_1 ν k f M * affinePairingV2_1 ν k g M =
        F k M * G k M + (U k M * G k M + V k M * F k M + U k M * V k M) := by
    rw [hX, hY]
    ring
  simp_rw [heq]
  have h₁ := (hUL k).integrable_mul (hG k)
  have h₂ := (hVL k).integrable_mul (hF k)
  have h₃ := (hUL k).integrable_mul (hVL k)
  have h4 := integral_add ((hF k).integrable_mul (hG k)) ((h₁.add h₂).add h₃)
  have h5 := integral_add (h₁.add h₂) h₃
  have h6 := integral_add h₁ h₂
  simp only [Pi.add_apply, Pi.mul_apply] at h4 h5 h6
  rw [h4, h5, h6]

end TiltedIsing.V2

end
