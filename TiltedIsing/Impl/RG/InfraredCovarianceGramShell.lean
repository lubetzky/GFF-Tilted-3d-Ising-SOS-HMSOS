-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceGram
import Mathlib.Tactic

/-! # Uniform L¹ bound of the actual shell multiplier

The Fourier measure and the simple-zero normalization give one power of
`s_j`, as used for the Gram norms in the proof of Lemma 5.18 [`lem:infrared-covariance`].
-/

public section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace TiltedIsing.Impl.RG

/-- The shell dilation changes its multiplier L¹ norm by exactly `s_j`. -/
theorem shellMultiplier_integral_norm_rescale (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) :
    ∫ q, ‖shellMultiplier D j flavor q‖ = infraredScale D j *
      ∫ q, ‖rescaledShellMultiplier D j flavor q‖ := by
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have he : (fun q => ‖rescaledShellMultiplier D j flavor q‖) =
      fun q => s * ‖shellMultiplier D j flavor (s • q)‖ := by
    funext q
    change ‖(s : ℂ) * shellMultiplier D j flavor (s * q.1, s * q.2)‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rfl
  rw [he, integral_const_mul]
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖shellMultiplier D j flavor q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  rw [hscale]
  change _ = s * (s * ((s ^ 2)⁻¹ * _))
  field_simp

/-- The actual nonlinear shell multiplier has L¹ norm at most `C s_j`,
with a single constant before all scales and both flavors. -/
theorem shellMultiplier_uniform_integral_norm (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      ∫ q, ‖shellMultiplier D j flavor q‖ ≤ C * infraredScale D j := by
  obtain ⟨A, B, hA, hB, hb⟩ := rescaledShellMultiplier_uniform_coordinate_jets D
  let K := Metric.closedBall (0 : ℝ × ℝ) 2
  let C := A * ((volume K).toReal + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have hsm : ContDiff ℝ ∞ (rescaledShellMultiplier D j flavor) := by
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => infraredScale D j • q) :=
      contDiff_id.const_smul _
    exact ((shellMultiplier_contDiff D j flavor).comp hmap).const_smul (infraredScale D j : ℂ)
  have hsup : Function.support (rescaledShellMultiplier D j flavor) ⊆ K := by
    intro q hq
    have h := rescaledShellMultiplier_ne_zero_implies_common_annulus D j flavor q hq
    exact (Metric.mem_closedBall.mpr (by
      simpa only [dist_zero_right] using (momentumProductNorm_le q).trans h.2))
  have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
    (isCompact_closedBall (0 : ℝ × ℝ) 2) hsup A hA.le (fun q => by
      simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
        shellPartialYIterate] using hb j flavor q 0 0)
  change (∫ q, ‖rescaledShellMultiplier D j flavor q‖) ≤ A * (volume K).toReal at hbound
  rw [shellMultiplier_integral_norm_rescale]
  calc
    _ ≤ infraredScale D j * (A * (volume K).toReal) := mul_le_mul_of_nonneg_left hbound hs.le
    _ ≤ C * infraredScale D j := by dsimp [C]; nlinarith

/-- The equal-modulus factorization gives the source's concrete annular
Hilbert space, rather than merely an abstract factorization. -/
theorem shellInverseFourier_hasGram_of_integral_norm_le
    (D : InfraredShellData) (j : ℕ) (m : ℝ × ℝ → ℂ)
    (hm : Integrable m) (hsupp : ∀ q, q ∉ infraredMomentumAnnulus D j → m q = 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∫ q, ‖m q‖ ≤ B) :
    HasInfraredGramRepresentation D j (shellInverseFourier m)
      (Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * B)) := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let μ := volume.restrict (infraredMomentumAnnulus D j)
  have hmi : Integrable (fun q => (N : ℂ) * m q) μ :=
    (hm.const_mul (N : ℂ)).restrict
  obtain ⟨A, B', hinner, hA, hB'⟩ := infraredGram_representation hmi
  have hmass : (∫ q, ‖(N : ℂ) * m q‖ ∂μ) ≤ N * B := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    rw [integral_const_mul]
    have he : (∫ q, ‖m q‖ ∂μ) = ∫ q, ‖m q‖ := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by rw [hsupp q hq, norm_zero])
    rw [he]
    exact mul_le_mul_of_nonneg_left hbound hN.le
  refine ⟨fun x => A ((x.1 : ℝ), (x.2 : ℝ)), fun y => B' ((y.1 : ℝ), (y.2 : ℝ)), ?_, ?_, ?_⟩
  · intro x y
    rw [← hinner]
    have he : (∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (((x.1 : ℝ), (x.2 : ℝ)) - ((y.1 : ℝ), (y.2 : ℝ))) : ℂ)) ∂μ) =
        ∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (((x.1 : ℝ), (x.2 : ℝ)) - ((y.1 : ℝ), (y.2 : ℝ))) : ℂ)) := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq]; simp)
    rw [he]
    simp [shellInverseFourier, momentumPairing, N, Measure.volume_eq_prod,
      RCLike.real_smul_eq_coe_mul, ← integral_const_mul, mul_assoc]
  · intro x
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr
    exact (hA _).trans_le hmass
  · intro y
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr
    exact (hB' _).trans_le hmass

/-- Concrete annular L² Gram vectors for the actual nonlinear shell.
Both vector norms are bounded by a uniform constant times `√s_j`. -/
theorem shellCovariance_uniform_gram (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasInfraredGramRepresentation D j (shellCovariance D j flavor)
        (C * Real.sqrt (infraredScale D j)) := by
  obtain ⟨B, hB, hbound⟩ := shellMultiplier_uniform_integral_norm D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨Real.sqrt (N * B), Real.sqrt_pos.mpr (mul_pos hN hB), ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have h := shellInverseFourier_hasGram_of_integral_norm_le D j
    (shellMultiplier D j flavor) (shellMultiplier_integrable D j flavor)
    (fun q hq => shellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq)
    (B * infraredScale D j) (mul_nonneg hB.le hs.le) (hbound j flavor)
  change HasInfraredGramRepresentation D j (shellInverseFourier (shellMultiplier D j flavor)) _
  rw [show Real.sqrt (N * B) * Real.sqrt (infraredScale D j) =
    Real.sqrt (((2 * Real.pi) ^ 2)⁻¹ * (B * infraredScale D j)) by
      rw [← Real.sqrt_mul (mul_pos hN hB).le]; congr 1; dsimp [N]; ring]
  exact h

end TiltedIsing.Impl.RG
