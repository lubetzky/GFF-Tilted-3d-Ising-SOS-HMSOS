-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTreeIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientChart
public import TiltedIsing.Impl.RG.ReferenceUVShellDecay
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
public import TiltedIsing.Impl.RG.ReferenceUVBubbleMoment
import Mathlib.Tactic

/-! # The two kinds of lines of a torus selection: periodicity and central decay

A retained torus selection has two kinds of lines: the
covariance lines, carrying the torus band `referenceUV_spatialBand`, and the potential
lines, carrying the periodized Gaussian `referenceUV_gaussianTorusPotential`. Both have
`L`-periodic absolute values (`referencePlanar_spatialBand_enorm_add_shift`,
`referencePlanar_toSquareTorus_add_shift`), and on the central square both are dominated,
uniformly in `L ≥ 1`, by one even integrable profile `A (1 + ‖y‖)^{-3}`
(`referencePlanar_lineMajorant`). The band decay is `referenceUV_finiteShell_decay`; the
Gaussian decay is `referenceUV_theta_jets_le`.
-/

public section

open MeasureTheory Filter Topology Set Function
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The absolute value of the torus band is `L`-periodic. -/
theorem referencePlanar_spatialBand_enorm_add_shift (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n : ℕ) (ω : Bool) (d : ℝ × ℝ) (z : ℤ × ℤ) :
    ‖referenceUV_spatialBand L hL M h n ω (d + referencePlanar_shift L z)‖ₑ =
      ‖referenceUV_spatialBand L hL M h n ω d‖ₑ := by
  rw [show referencePlanar_shift L z = (L * (z.1 : ℝ), L * (z.2 : ℝ)) from rfl,
    referenceUV_spatialBand_add_image, enorm_mul]
  unfold referenceDensityTorusImageSign
  split_ifs <;> simp

/-- The torus quotient is invariant under the lattice. -/
theorem referencePlanar_toSquareTorus_add_shift (L : ℝ) (d : ℝ × ℝ) (z : ℤ × ℤ) :
    referenceUV_toSquareTorus L (d + referencePlanar_shift L z) =
      referenceUV_toSquareTorus L d := by
  have h1 (t : ℝ) (k : ℤ) : ((t + L * k : ℝ) : AddCircle L) = (t : AddCircle L) := by
    rw [show L * (k : ℝ) = k • L by simp [mul_comm]]
    simp
  simp only [referenceUV_toSquareTorus, referencePlanar_shift, Prod.fst_add, Prod.snd_add, h1]

/-- `e^{-a√t} ≤ C (1 + t)^{-3}`. -/
theorem referencePlanar_exp_neg_sqrt_le (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      Real.exp (-a * Real.sqrt t) ≤ C * (1 + t) ^ (-3 : ℝ) := by
  refine ⟨4 + 4 * 720 / a ^ 6, by positivity, fun t ht => ?_⟩
  set s := Real.sqrt t with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  have hts : t = s ^ 2 := (Real.sq_sqrt ht).symm
  have h1t : 0 < 1 + t := by linarith
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1t.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hcube : (1 + t) ^ 3 ≤ 4 * (1 + s ^ 6) := by
    rw [hts]
    have hu : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_nonneg (sq_nonneg (1 - s ^ 2)) (by linarith : (0 : ℝ) ≤ 1 + s ^ 2)]
  have hexp : (a * s) ^ 6 / 720 ≤ Real.exp (a * s) := by
    have := Real.pow_div_factorial_le_exp (a * s) (by positivity) 6
    simpa [Nat.factorial] using this
  have he : 0 < Real.exp (a * s) := Real.exp_pos _
  have hs6 : s ^ 6 ≤ 720 / a ^ 6 * Real.exp (a * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [mul_pow] at hexp
    nlinarith
  have hinv : Real.exp (-a * s) * Real.exp (a * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hle1 : Real.exp (-a * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  calc Real.exp (-a * s) * (1 + t) ^ 3 ≤ Real.exp (-a * s) * (4 * (1 + s ^ 6)) :=
        mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le
    _ = 4 * Real.exp (-a * s) + 4 * (Real.exp (-a * s) * s ^ 6) := by ring
    _ ≤ 4 * 1 + 4 * (Real.exp (-a * s) * (720 / a ^ 6 * Real.exp (a * s))) := by
        gcongr
    _ = 4 + 4 * 720 / a ^ 6 := by
        rw [show Real.exp (-a * s) * (720 / a ^ 6 * Real.exp (a * s)) =
          720 / a ^ 6 * (Real.exp (-a * s) * Real.exp (a * s)) by ring, hinv]
        ring

/-- The Gaussian is dominated by a stretched exponential: `e^{-t²/4} ≤ e² e^{-√t}`. -/
private theorem exp_neg_sq_div_four_le (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / 4) ≤ Real.exp 2 * Real.exp (-1 * Real.sqrt t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs := Real.sq_sqrt ht
  set s := Real.sqrt t
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  rw [← hs]
  nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg (s - 1)]

/-- The decay profile `(1 + ‖y‖)^{-3}`, integrable on the plane. -/
theorem referencePlanar_decayProfile_lintegral_ne_top :
    ∫⁻ y : ℝ × ℝ, ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ)) ≠ ∞ := by
  refine (finite_integral_one_add_norm (E := ℝ × ℝ) (μ := volume) ?_).ne
  simp [Module.finrank_prod]
  norm_num

/-- **The common line majorant.** At fixed cutoff data `h + n ≤ M`, there is an
even integrable profile `g ≤ B` dominating, for every side `L ≥ 1`, the torus band and
the periodized Gaussian on the central square. -/
theorem referencePlanar_lineMajorant (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) :
    ∃ g : ℝ × ℝ → ℝ≥0∞, Measurable g ∧ ∫⁻ y, g y ≠ ∞ ∧ (∀ y, g (-y) = g y) ∧
      ∃ B : ℝ≥0∞, B ≠ ∞ ∧ 1 ≤ B ∧ (∀ y, g y ≤ B) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ hL : 0 < L,
        (∀ ω d, ‖d‖ ≤ L / 2 → ‖referenceUV_spatialBand L hL M h n ω d‖ₑ ≤ g d) ∧
        (∀ d, ‖d‖ ≤ L / 2 →
          ‖referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L d)‖ₑ ≤ g d) := by
  let s : ℝ := (2 : ℝ) ^ (h + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C, a, hC, ha, hdec⟩ := referenceUV_finiteShell_decay s hs
  set a' := min (a * Real.sqrt s) 1 with ha'
  have ha'0 : 0 < a' := lt_min (mul_pos ha (Real.sqrt_pos.2 hs)) one_pos
  obtain ⟨Cd, hCd, hCdle⟩ := referencePlanar_exp_neg_sqrt_le a' ha'0
  set Mθ : ℝ := 10 * (∑' k : ℤ, Real.exp (-(1 / 16) * (k : ℝ) ^ 2)) with hMθ
  have hMθ0 : 0 ≤ Mθ := mul_nonneg (by norm_num) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  set Aband : ℝ := n * (C * (2 : ℝ) ^ (M : ℤ))
  set Apot : ℝ := Real.pi⁻¹ * Mθ ^ 2 * Real.exp 2
  set A : ℝ := (Aband + Apot) * Cd
  have hAband : 0 ≤ Aband := by positivity
  have hApot : 0 ≤ Apot := by positivity
  have hA : 0 ≤ A := by positivity
  let g : ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (A * (1 + ‖y‖) ^ (-3 : ℝ))
  have hprof (y : ℝ × ℝ) : (1 + ‖y‖) ^ (-3 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  refine ⟨g, ?_, ?_, fun y => by simp [g], max 1 (ENNReal.ofReal A), by simp, le_max_left _ _,
    fun y => ?_, fun L hL1 hL => ⟨fun ω d hd => ?_, fun d hd => ?_⟩⟩
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_const.add continuous_norm.measurable).pow_const _))
  · have : (fun y : ℝ × ℝ => g y) =
        fun y => ENNReal.ofReal A * ENNReal.ofReal ((1 + ‖y‖) ^ (-3 : ℝ)) := by
      funext y; exact ENNReal.ofReal_mul hA
    rw [this, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top referencePlanar_decayProfile_lintegral_ne_top
  · exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hA (hprof y))).trans (le_max_right _ _)
  · -- the band
    have hdecay : Real.exp (-(a * Real.sqrt s) * Real.sqrt ‖d‖) ≤ Cd * (1 + ‖d‖) ^ (-3 : ℝ) :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg ‖d‖, min_le_left (a * Real.sqrt s) 1])).trans
        (hCdle _ (norm_nonneg d))
    have hshell (j : ℕ) (hj : j ∈ Finset.range n) :
        ‖referenceDensityFiniteTorusShellKernel L hL M (h + 1 + (j : ℤ)) ω d‖ ≤
          C * (2 : ℝ) ^ (M : ℤ) * Real.exp (-(a * Real.sqrt s) * Real.sqrt ‖d‖) := by
      have hj' : (j : ℤ) < n := by exact_mod_cast Finset.mem_range.mp hj
      have hsc : h + 1 + (j : ℤ) ≤ M := by omega
      have hpos : s ≤ (2 : ℝ) ^ (h + 1 + (j : ℤ)) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have h1 := hdec L hL M (h + 1 + j) ω d hsc
        (hpos.trans (le_mul_of_one_le_left (by positivity) hL1)) hd
      refine h1.trans ?_
      have h2 : (2 : ℝ) ^ (h + 1 + (j : ℤ)) ≤ (2 : ℝ) ^ (M : ℤ) :=
        zpow_le_zpow_right₀ one_le_two hsc
      have h3 : Real.exp (-a * Real.sqrt ((2 : ℝ) ^ (h + 1 + (j : ℤ)) * ‖d‖)) ≤
          Real.exp (-(a * Real.sqrt s) * Real.sqrt ‖d‖) := by
        rw [Real.exp_le_exp]
        calc
          _ ≤ -a * Real.sqrt (s * ‖d‖) := mul_le_mul_of_nonpos_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpos (norm_nonneg d))) (neg_nonpos.mpr ha.le)
          _ = _ := by rw [Real.sqrt_mul hs.le]; ring
      have := mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      nlinarith [hC]
    have hband : ‖referenceUV_spatialBand L hL M h n ω d‖ ≤
        Aband * Real.exp (-(a * Real.sqrt s) * Real.sqrt ‖d‖) := by
      unfold referenceUV_spatialBand
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hshell).trans_eq ?_)
      simp [Aband]; ring
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (hband.trans ?_)
    calc Aband * Real.exp (-(a * Real.sqrt s) * Real.sqrt ‖d‖) ≤ Aband * (Cd * (1 + ‖d‖) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdecay hAband
      _ ≤ A * (1 + ‖d‖) ^ (-3 : ℝ) := by
          have : 0 ≤ Apot * (Cd * (1 + ‖d‖) ^ (-3 : ℝ)) := by positivity
          simp only [A]; nlinarith
  · -- the periodized Gaussian
    have hd1 : |d.1| ≤ L / 2 := (norm_fst_le d).trans hd
    have hd2 : |d.2| ≤ L / 2 := (norm_snd_le d).trans hd
    have hL0 : L ≠ 0 := hL.ne'
    have hc1 : ‖(d.1 : AddCircle L)‖ = |d.1| :=
      (AddCircle.norm_coe_eq_abs_iff (p := L) hL0).mpr (by rwa [abs_of_pos hL])
    have hc2 : ‖(d.2 : AddCircle L)‖ = |d.2| :=
      (AddCircle.norm_coe_eq_abs_iff (p := L) hL0).mpr (by rwa [abs_of_pos hL])
    obtain ⟨hθ1, -, -⟩ := referenceUV_theta_jets_le hL1 d.1
    obtain ⟨hθ2, -, -⟩ := referenceUV_theta_jets_le hL1 d.2
    simp only [hc1, hc2] at hθ1 hθ2
    have hsq : ‖d‖ ^ 2 ≤ d.1 ^ 2 + d.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total |d.1| |d.2| with h12 | h12
      · rw [max_eq_right h12, sq_abs]; nlinarith [sq_nonneg d.1]
      · rw [max_eq_left h12, sq_abs]; nlinarith [sq_nonneg d.2]
    have hgauss : Real.exp (-|d.1| ^ 2 / 4) * Real.exp (-|d.2| ^ 2 / 4) ≤
        Real.exp (-‖d‖ ^ 2 / 4) := by
      rw [← Real.exp_add, Real.exp_le_exp, sq_abs, sq_abs]; linarith
    have hpot : ‖referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L d)‖ ≤
        Real.pi⁻¹ * Mθ ^ 2 * Real.exp (-‖d‖ ^ 2 / 4) := by
      rw [referenceUV_gaussianTorusPotential_toSquareTorus, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      calc Real.pi⁻¹ * |referenceUV_theta L d.1| * |referenceUV_theta L d.2| ≤
            Real.pi⁻¹ * (Mθ * Real.exp (-|d.1| ^ 2 / 4)) * (Mθ * Real.exp (-|d.2| ^ 2 / 4)) := by
            gcongr
        _ = Real.pi⁻¹ * Mθ ^ 2 * (Real.exp (-|d.1| ^ 2 / 4) * Real.exp (-|d.2| ^ 2 / 4)) := by
            ring
        _ ≤ _ := by gcongr
    have hdecay : Real.exp (-‖d‖ ^ 2 / 4) ≤ Real.exp 2 * (Cd * (1 + ‖d‖) ^ (-3 : ℝ)) := by
      refine (exp_neg_sq_div_four_le _ (norm_nonneg d)).trans ?_
      gcongr
      refine (Real.exp_le_exp.mpr ?_).trans (hCdle _ (norm_nonneg d))
      nlinarith [Real.sqrt_nonneg ‖d‖, min_le_right (a * Real.sqrt s) 1]
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (hpot.trans ?_)
    calc Real.pi⁻¹ * Mθ ^ 2 * Real.exp (-‖d‖ ^ 2 / 4) ≤
          Real.pi⁻¹ * Mθ ^ 2 * (Real.exp 2 * (Cd * (1 + ‖d‖) ^ (-3 : ℝ))) := by gcongr
      _ = Apot * (Cd * (1 + ‖d‖) ^ (-3 : ℝ)) := by simp only [Apot]; ring
      _ ≤ A * (1 + ‖d‖) ^ (-3 : ℝ) := by
          have : 0 ≤ Aband * (Cd * (1 + ‖d‖) ^ (-3 : ℝ)) := by positivity
          simp only [A]; nlinarith

end TiltedIsing.Impl.RG
