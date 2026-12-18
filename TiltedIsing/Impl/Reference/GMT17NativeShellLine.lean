-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
public import Mathlib.Analysis.Complex.Norm
public import TiltedIsing.External.Defs.GMT17NativeShellDirac
public import TiltedIsing.External.Defs.GMT17NativeShellSineMomentum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The massless line on a common inner shell

GMT17 (6.4), (6.43), (6.45), and the proof of Lemma 5.23 [`lem:reference-localization-comparison`].
The chiralities `true` and `false` are respectively `+1` and `-1`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG

/-- Eq. (6.45), in the fields used for contracting shell `J`. -/
noncomputable def dressed (J : ℕ) (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (shell J p : ℂ) * (1 + z) / (1 + z * (cutoff J p : ℂ))

/-- The native normalized massless covariance. -/
noncomputable def nativeLine (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  dressed J z p / (2 * dirac ω (sineMomentum p))

/-- The massless sine line in the fields `φ = √2 ψ_GMT`. -/
noncomputable def phiLine (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  dressed J z p / dirac ω (sineMomentum p)

/-- The reference line with linear dispersion in the same fields. -/
noncomputable def taylorLine (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  dressed J z p / dirac ω p

/-- The defect oriented Taylor minus sine. -/
noncomputable def taylorMinusSine (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  dressed J z p * ((dirac ω p)⁻¹ - (dirac ω (sineMomentum p))⁻¹)

/-- The positive square root used in the change of field units. -/
noncomputable def fieldFactor : ℂ := (Real.sqrt 2 : ℝ)

theorem fieldFactor_sq : fieldFactor ^ 2 = 2 := by
  unfold fieldFactor
  norm_cast
  exact Real.sq_sqrt (by norm_num)

theorem fieldFactor_ne_zero : fieldFactor ≠ 0 := by
  intro h
  have hh := fieldFactor_sq
  rw [h] at hh
  norm_num at hh

theorem covariance_dictionary (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) :
    phiLine J z ω p = fieldFactor ^ 2 * nativeLine J z ω p ∧
    phiLine J z ω p = 2 * nativeLine J z ω p ∧
    phiLine J z ω p = taylorLine J z ω p - taylorMinusSine J z ω p := by
  rw [fieldFactor_sq]
  have hd : phiLine J z ω p = 2 * nativeLine J z ω p := by
    simp only [phiLine, nativeLine, div_eq_mul_inv, mul_inv_rev]
    ring_nf
  exact ⟨hd, hd, by simp only [phiLine, taylorLine, taylorMinusSine, div_eq_mul_inv]; ring⟩

theorem one_add_ne_zero_of_small {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 + z ≠ 0 := by
  intro h
  have he : z = -1 := eq_neg_of_add_eq_zero_right h
  have hh : (1 : ℝ) ≤ 1 / 2 := by simpa [he] using hz
  norm_num at hh

theorem dressed_denominator_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (J : ℕ) (p : ℝ × ℝ) :
    1 + z * (cutoff J p : ℂ) ≠ 0 := by
  apply one_add_ne_zero_of_small
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_range J p).1]
  exact (mul_le_mul_of_nonneg_left (cutoff_range J p).2 (norm_nonneg z)).trans
    (by simpa using hz)

/-- The nested low-pass subtraction gives exactly the transition factor of (6.45). -/
theorem dressed_eq_lowpass_sub {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (J : ℕ) (p : ℝ × ℝ) :
    dressed J z p =
      (1 + z) * ((cutoff J p : ℂ) / (1 + z * (cutoff J p : ℂ)) -
        (cutoff (J + 1) p : ℂ) / (1 + z)) := by
  have hprod : (cutoff J p : ℂ) * (cutoff (J + 1) p : ℂ) = (cutoff (J + 1) p : ℂ) := by
    exact_mod_cast cutoff_mul_next J p
  have h₁ := one_add_ne_zero_of_small hz
  have h₂ := dressed_denominator_ne_zero hz J p
  have hterm : (cutoff (J + 1) p : ℂ) * ((1 + z) / (1 + z * (cutoff J p : ℂ))) =
      (cutoff (J + 1) p : ℂ) := by
    rw [mul_div_assoc', div_eq_iff h₂]
    linear_combination -z * hprod
  rw [dressed, shell, Complex.ofReal_sub, mul_div_assoc, sub_mul, hterm, mul_sub]
  have hcancel : (1 + z) * ((cutoff (J + 1) p : ℂ) / (1 + z)) =
      (cutoff (J + 1) p : ℂ) := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ h₁]
  rw [hcancel]
  ring_nf

theorem dressed_ne_zero {J : ℕ} {z : ℂ} {p : ℝ × ℝ} (hz : ‖z‖ ≤ 1 / 2) (hp : shell J p ≠ 0) :
    dressed J z p ≠ 0 :=
  div_ne_zero (mul_ne_zero (by exact_mod_cast hp) (one_add_ne_zero_of_small hz))
    (dressed_denominator_ne_zero hz J p)

theorem dirac_norm (ω : Bool) (p : ℝ × ℝ) : ‖dirac ω p‖ = momentumNorm p := by
  cases ω <;> simp [dirac, momentumNorm, Complex.norm_def, Complex.normSq_apply, add_comm, pow_two]

private theorem momentum_sq (p : ℝ × ℝ) : momentumNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_coordinates (p : ℝ × ℝ) :
    |p.1| ≤ momentumNorm p ∧ |p.2| ≤ momentumNorm p := by
  have h := momentumProductNorm_le p
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
  exact h

private theorem sine_lower {t : ℝ} (ht : |t| ≤ 9 / 4) : |t| / 8 ≤ |Real.sin t| := by
  have hsq : |t| ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by gcongr
  have hc : |t| ^ 3 ≤ (9 / 4 : ℝ) ^ 2 * |t| := by nlinarith [mul_le_mul_of_nonneg_right hsq (abs_nonneg t)]
  have htri : |t| ≤ |t - Real.sin t| + |Real.sin t| := by
    simpa only [sub_add_cancel] using abs_add_le (t - Real.sin t) (Real.sin t)
  linarith [Real.abs_sub_sin_le t, abs_nonneg t]

private theorem sine_momentum_lower {p : ℝ × ℝ} (hp : momentumNorm p ≤ 9 / 4) :
    momentumNorm p / 8 ≤ momentumNorm (sineMomentum p) := by
  have h₁ := sine_lower ((abs_coordinates p).1.trans hp)
  have h₂ := sine_lower ((abs_coordinates p).2.trans hp)
  have hs₁ := (sq_le_sq₀ (by positivity : 0 ≤ |p.1| / 8) (abs_nonneg _)).mpr h₁
  have hs₂ := (sq_le_sq₀ (by positivity : 0 ≤ |p.2| / 8) (abs_nonneg _)).mpr h₂
  rw [div_pow, sq_abs, sq_abs] at hs₁ hs₂
  apply (sq_le_sq₀ (div_nonneg (momentumNorm_nonneg p) (by norm_num : (0 : ℝ) ≤ 8))
    (momentumNorm_nonneg _)).mp
  rw [div_pow, momentum_sq, momentum_sq]
  change (p.1 ^ 2 + p.2 ^ 2) / (8 : ℝ) ^ 2 ≤ Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2
  linarith

private theorem dirac_sub (ω : Bool) (p q : ℝ × ℝ) :
    dirac ω p - dirac ω q = dirac ω (p - q) := by
  cases ω <;> apply Complex.ext <;> simp [dirac, sub_neg_eq_add] <;> ring

private theorem momentum_le_sum_abs (p : ℝ × ℝ) :
    momentumNorm p ≤ |p.1| + |p.2| := by
  apply (sq_le_sq₀ (momentumNorm_nonneg _) (by positivity)).mp
  rw [momentum_sq]
  nlinarith [sq_abs p.1, sq_abs p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]

private theorem dirac_sine_defect_le (ω : Bool) (p : ℝ × ℝ) :
    ‖dirac ω p - dirac ω (sineMomentum p)‖ ≤ momentumNorm p ^ 3 / 3 := by
  rw [dirac_sub, dirac_norm]
  have h₁ : |p.1| ^ 3 ≤ momentumNorm p ^ 3 := by gcongr; exact (abs_coordinates p).1
  have h₂ : |p.2| ^ 3 ≤ momentumNorm p ^ 3 := by gcongr; exact (abs_coordinates p).2
  refine (momentum_le_sum_abs _).trans ?_
  change |p.1 - Real.sin p.1| + |p.2 - Real.sin p.2| ≤ _
  linarith [Real.abs_sub_sin_le p.1, Real.abs_sub_sin_le p.2]

private theorem radius_pos (J : ℕ) : 0 < radius J := by unfold radius; positivity

private theorem radius_le_one (J : ℕ) : radius J ≤ 1 := by
  apply (inv_le_one₀ (by positivity : 0 < (2 : ℝ) ^ J)).mpr
  exact one_le_pow₀ (by norm_num)

theorem line_denominators (J : ℕ) (ω : Bool) (p : ℝ × ℝ) (hp : shell J p ≠ 0) :
    (Real.pi / 6) * radius J < ‖dirac ω p‖ ∧
    (Real.pi / 48) * radius J < ‖dirac ω (sineMomentum p)‖ := by
  have h := shell_annulus hp
  have hr := radius_pos J
  have hh : momentumNorm p ≤ 9 / 4 := by
    have ht := mul_le_mul_of_nonneg_left (radius_le_one J)
      (show 0 ≤ 2 * Real.pi / 3 by positivity)
    linarith [h.2, Real.pi_lt_d2]
  rw [dirac_norm, dirac_norm]
  exact ⟨h.1, by linarith [h.1, sine_momentum_lower hh]⟩

/-- The sine minus Taylor remainder has the sign displayed in the proof of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem sine_remainder_fraction (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) (hp : shell J p ≠ 0) :
    -taylorMinusSine J z ω p =
      dressed J z p * ((dirac ω p - dirac ω (sineMomentum p)) /
        (dirac ω p * dirac ω (sineMomentum p))) := by
  obtain ⟨hL, hS⟩ := line_denominators J ω p hp
  have hL' : dirac ω p ≠ 0 := norm_pos_iff.mp ((mul_pos (by positivity : 0 < Real.pi / 6) (radius_pos J)).trans hL)
  have hS' : dirac ω (sineMomentum p) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (by positivity : 0 < Real.pi / 48) (radius_pos J)).trans hS)
  unfold taylorMinusSine
  field_simp
  ring

/-- Relative pointwise bound with the complete transition dressing on both sides. -/
theorem sine_remainder_relative (J : ℕ) (z : ℂ) (ω : Bool) (p : ℝ × ℝ) :
    ‖taylorMinusSine J z ω p‖ ≤ 14 * radius J ^ 2 * ‖taylorLine J z ω p‖ := by
  by_cases hf : shell J p = 0
  · simp [hf, taylorMinusSine, dressed]
    positivity
  have h := shell_annulus hf
  have hr := radius_pos J
  have hp : 0 < momentumNorm p := (mul_pos (by positivity : 0 < Real.pi / 6) (radius_pos J)).trans h.1
  have hup : momentumNorm p ≤ (9 / 4) * radius J := by
    have hc : 2 * Real.pi / 3 ≤ 9 / 4 := by linarith [Real.pi_lt_d2]
    exact h.2.le.trans (mul_le_mul_of_nonneg_right hc hr.le)
  have hsmall : momentumNorm p ≤ 9 / 4 :=
    hup.trans (by simpa using mul_le_mul_of_nonneg_left (radius_le_one J) (by norm_num : (0 : ℝ) ≤ 9 / 4))
  have hS := sine_momentum_lower hsmall
  have hSpos : 0 < ‖dirac ω (sineMomentum p)‖ := by rw [dirac_norm]; linarith
  have hsq : momentumNorm p ^ 2 ≤ (9 / 4 : ℝ) ^ 2 * radius J ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hdiff : ‖(dirac ω p - dirac ω (sineMomentum p)) / dirac ω (sineMomentum p)‖ ≤
      14 * radius J ^ 2 := by
    rw [norm_div]
    apply (div_le_iff₀ hSpos).mpr
    have hmul := mul_le_mul_of_nonneg_right hsq hp.le
    rw [dirac_norm]
    have hscaled := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 14 * radius J ^ 2)
    calc
      _ ≤ momentumNorm p ^ 3 / 3 := dirac_sine_defect_le ω p
      _ ≤ 14 * radius J ^ 2 * (momentumNorm p / 8) := by
        nlinarith only [hmul, mul_nonneg (sq_nonneg (radius J)) hp.le]
      _ ≤ _ := hscaled
  have hfactor : -taylorMinusSine J z ω p =
      ((dirac ω p - dirac ω (sineMomentum p)) / dirac ω (sineMomentum p)) *
        taylorLine J z ω p := by
    rw [sine_remainder_fraction J z ω p hf, taylorLine, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← norm_neg, hfactor, norm_mul]
  exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)

/-- At a transition midpoint the two orientations really have opposite signs. -/
theorem midpoint_wrong_sign_ne {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (J : ℕ) (ω : Bool) :
    phiLine J z ω (middleMomentum J) ≠
      taylorLine J z ω (middleMomentum J) + taylorMinusSine J z ω (middleMomentum J) := by
  let p := middleMomentum J
  have hp := middleMomentum_mem_shell J
  have hd : dirac ω p ≠ dirac ω (sineMomentum p) := by
    intro h
    have hm : 0 < p.1 := mul_pos (by positivity) (radius_pos J)
    have hi := congrArg Complex.im h
    change -p.1 = -Real.sin p.1 at hi
    linarith [Real.sin_lt hm]
  have hdefect : taylorMinusSine J z ω p ≠ 0 := by
    exact mul_ne_zero (dressed_ne_zero hz hp)
      (sub_ne_zero.mpr (fun h => hd (inv_injective h)))
  intro heq
  have hline := (covariance_dictionary J z ω p).2.2
  apply hdefect
  linear_combination (hline - heq) / 2

end TiltedIsing.Impl.Reference.GMT17NativeShell
