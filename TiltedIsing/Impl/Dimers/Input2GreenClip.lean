-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2GreenQuadrature
public import TiltedIsing.Impl.Dimers.Input2GreenTail
public import TiltedIsing.Impl.Dimers.Input2SeamGreenLimit
public import TiltedIsing.Impl.Dimers.TorusPressureZeroControl

import Mathlib.Tactic

/-!
# The clipped Green integrand

For the stage E convergence of the tagged Green sums, the singular integrand `e^{i k·x} / μ(k)` of
`freeGreenKernel` is replaced by the Lipschitz integrand
`e^{i k·x} conj(μ(k)) / max(δ², |μ(k)|²)`. The module proves the Lipschitz bound, the domination by
the singular integrand, the pointwise difference estimate near the two zeros of the symbol, and the
reduction of the grid sums of the singular integrand to grid sums of `1/μ`.
-/

public section

open Classical MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.Dimers

open RG

/-- The clipped reciprocal `conj z / max(δ², |z|²)` of a complex number. -/
@[expose] noncomputable def clipRecip (δ : ℝ) (z : ℂ) : ℂ :=
  conj z * (((max (δ ^ 2) (‖z‖ ^ 2))⁻¹ : ℝ) : ℂ)

/-- The clipped Green integrand. -/
@[expose] noncomputable def greenClip (w : LiquidHoneycombWeights) (δ : ℝ) (x : ℤ × ℤ)
    (k : ℝ × ℝ) : ℂ :=
  clipRecip δ (kasteleynSymbol w k) *
    Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))

theorem clipRecip_zero (δ : ℝ) : clipRecip δ 0 = 0 := by simp [clipRecip]

/-- For a nonzero `z`, the clipped reciprocal is a real factor `t ∈ (0, 1]` times `z⁻¹`, with
`t = 1` as soon as `δ ≤ |z|`. -/
theorem clipRecip_factor (δ : ℝ) (hδ : 0 < δ) (z : ℂ) (hz : z ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (δ ≤ ‖z‖ → t = 1) ∧ clipRecip δ z = (t : ℂ) * z⁻¹ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hA : 0 < max (δ ^ 2) (‖z‖ ^ 2) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨‖z‖ ^ 2 / max (δ ^ 2) (‖z‖ ^ 2), by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one hA]; exact le_max_right _ _
  · intro hle
    have : δ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    rw [max_eq_right this, div_self (by positivity)]
  · have hnC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hAC : (((max (δ ^ 2) (‖z‖ ^ 2) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    rw [clipRecip, Complex.inv_def, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

theorem norm_clipRecip_le (δ : ℝ) (hδ : 0 < δ) (z : ℂ) : ‖clipRecip δ z‖ ≤ ‖z⁻¹‖ := by
  by_cases hz : z = 0
  · subst hz; simp [clipRecip_zero]
  · obtain ⟨t, ht0, ht1, -, he⟩ := clipRecip_factor δ hδ z hz
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1

theorem norm_inv_sub_clipRecip_le (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    ‖z⁻¹ - clipRecip δ z‖ ≤ if ‖z‖ < δ then ‖z⁻¹‖ else 0 := by
  by_cases hz : z = 0
  · subst hz; simp only [inv_zero, clipRecip_zero, sub_zero, norm_zero]
    exact ite_nonneg (le_refl _) (le_refl _)
  · obtain ⟨t, ht0, ht1, ht, he⟩ := clipRecip_factor δ hδ z hz
    have h1 : z⁻¹ - clipRecip δ z = ((1 - t : ℝ) : ℂ) * z⁻¹ := by rw [he]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hlt
    · rw [abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · rw [ht (not_lt.mp hlt)]; simp

theorem norm_clipRecip_le_inv (δ : ℝ) (hδ : 0 < δ) (z : ℂ) : ‖clipRecip δ z‖ ≤ δ⁻¹ := by
  have hA : 0 < max (δ ^ 2) (‖z‖ ^ 2) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rw [clipRecip, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hA), ← div_eq_mul_inv, div_le_iff₀ hA]
  rcases le_total ‖z‖ δ with h | h
  · have : ‖z‖ * δ ≤ δ ^ 2 := by nlinarith [norm_nonneg z]
    calc ‖z‖ = δ⁻¹ * (‖z‖ * δ) := by field_simp
      _ ≤ δ⁻¹ * δ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ δ⁻¹ * max (δ ^ 2) (‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have : ‖z‖ * δ ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    calc ‖z‖ = δ⁻¹ * (‖z‖ * δ) := by field_simp
      _ ≤ δ⁻¹ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ δ⁻¹ * max (δ ^ 2) (‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- The clipped reciprocal is Lipschitz on the ball of radius `S`. -/
theorem clipRecip_sub_le (δ : ℝ) (hδ : 0 < δ) (S : ℝ) (z z' : ℂ) (hz : ‖z‖ ≤ S)
    (hz' : ‖z'‖ ≤ S) :
    ‖clipRecip δ z - clipRecip δ z'‖ ≤ (δ⁻¹ ^ 2 + 2 * S ^ 2 * δ⁻¹ ^ 4) * ‖z - z'‖ := by
  set A := max (δ ^ 2) (‖z‖ ^ 2) with hA
  set A' := max (δ ^ 2) (‖z'‖ ^ 2) with hA'
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hApos : δ ^ 2 ≤ A := le_max_left _ _
  have hA'pos : δ ^ 2 ≤ A' := le_max_left _ _
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hz
  have he : clipRecip δ z - clipRecip δ z' =
      conj (z - z') * ((A⁻¹ : ℝ) : ℂ) + conj z' * ((A⁻¹ - A'⁻¹ : ℝ) : ℂ) := by
    simp only [clipRecip, map_sub]
    push_cast
    ring
  have hAinv : A⁻¹ ≤ δ⁻¹ ^ 2 := by
    rw [inv_pow]; exact inv_anti₀ hδ2 hApos
  have hdiff : |A⁻¹ - A'⁻¹| ≤ |A - A'| * δ⁻¹ ^ 4 := by
    have hA0 : A ≠ 0 := (lt_of_lt_of_le hδ2 hApos).ne'
    have hA'0 : A' ≠ 0 := (lt_of_lt_of_le hδ2 hA'pos).ne'
    have h1 : A⁻¹ - A'⁻¹ = (A' - A) / (A * A') := by
      field_simp
    rw [h1, abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le hδ2 hApos),
      abs_of_pos (lt_of_lt_of_le hδ2 hA'pos), abs_sub_comm]
    have hp : δ ^ 2 * δ ^ 2 ≤ A * A' := mul_le_mul hApos hA'pos hδ2.le (by linarith)
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hp)]
    have : δ⁻¹ ^ 4 * (δ ^ 2 * δ ^ 2) = 1 := by field_simp
    calc |A - A'| = |A - A'| * (δ⁻¹ ^ 4 * (δ ^ 2 * δ ^ 2)) := by rw [this, mul_one]
      _ = |A - A'| * δ⁻¹ ^ 4 * (δ ^ 2 * δ ^ 2) := by ring
      _ ≤ |A - A'| * δ⁻¹ ^ 4 * (A * A') :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  have hAA : |A - A'| ≤ 2 * S * ‖z - z'‖ := by
    have h1 : |A - A'| ≤ |‖z‖ ^ 2 - ‖z'‖ ^ 2| := by
      have := abs_max_sub_max_le_abs (‖z‖ ^ 2) (‖z'‖ ^ 2) (δ ^ 2)
      simpa only [hA, hA', max_comm (δ ^ 2)] using this
    refine h1.trans ?_
    have h2 : |‖z‖ ^ 2 - ‖z'‖ ^ 2| = |‖z‖ - ‖z'‖| * (‖z‖ + ‖z'‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg z')), ← abs_mul]
      congr 1; ring
    rw [h2]
    have h3 : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le _ _
    have h4 : ‖z‖ + ‖z'‖ ≤ 2 * S := by linarith
    calc |‖z‖ - ‖z'‖| * (‖z‖ + ‖z'‖) ≤ ‖z - z'‖ * (2 * S) :=
          mul_le_mul h3 h4 (by positivity) (norm_nonneg _)
      _ = 2 * S * ‖z - z'‖ := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
      (lt_of_lt_of_le hδ2 hApos))]
  have hb : ‖z'‖ * |A⁻¹ - A'⁻¹| ≤ S * (2 * S * ‖z - z'‖ * δ⁻¹ ^ 4) :=
    mul_le_mul hz' (hdiff.trans (mul_le_mul_of_nonneg_right hAA (by positivity)))
      (abs_nonneg _) hS0
  have ha : ‖z - z'‖ * A⁻¹ ≤ ‖z - z'‖ * δ⁻¹ ^ 2 :=
    mul_le_mul_of_nonneg_left hAinv (norm_nonneg _)
  nlinarith

theorem kasteleynSymbol_norm_le (w : LiquidHoneycombWeights) (k : ℝ × ℝ) :
    ‖kasteleynSymbol w k‖ ≤ w.a + w.b + w.c := by
  have h1 : ‖Complex.exp (Complex.I * (k.1 : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I k.1
  have h2 : ‖Complex.exp (Complex.I * (k.2 : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I k.2
  unfold kasteleynSymbol
  calc _ ≤ ‖(w.a : ℂ) + (w.b : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ))‖ +
        ‖(w.c : ℂ) * Complex.exp (Complex.I * (k.2 : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖(w.a : ℂ)‖ + ‖(w.b : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ))‖) +
        ‖(w.c : ℂ) * Complex.exp (Complex.I * (k.2 : ℂ))‖ := by
      gcongr; exact norm_add_le _ _
    _ = w.a + w.b + w.c := by
      rw [norm_mul, norm_mul, h1, h2, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w.a_pos,
        abs_of_pos w.b_pos, abs_of_pos w.c_pos]
      ring

private theorem exp_imaginary_sub_le' (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have he : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul]
  have hn : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I y
  rw [hn, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

/-- The phase `exp (i k·x)` is Lipschitz with constant `|x₁| + |x₂|`. -/
theorem norm_greenPhase_sub_le (x : ℤ × ℤ) (p q : ℝ × ℝ) :
    ‖Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((q.1 * x.1 + q.2 * x.2 : ℝ) : ℂ))‖ ≤
      ((|(x.1 : ℝ)| + |(x.2 : ℝ)|)) * ‖p - q‖ := by
  refine (exp_imaginary_sub_le' _ _).trans ?_
  have he : p.1 * x.1 + p.2 * x.2 - (q.1 * x.1 + q.2 * x.2) =
      (p.1 - q.1) * x.1 + (p.2 - q.2) * x.2 := by ring
  rw [he]
  have h1 : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
  have h2 : |p.2 - q.2| ≤ ‖p - q‖ := norm_snd_le (p - q)
  calc |(p.1 - q.1) * x.1 + (p.2 - q.2) * x.2|
      ≤ |(p.1 - q.1) * x.1| + |(p.2 - q.2) * x.2| := abs_add_le _ _
    _ = |p.1 - q.1| * |(x.1 : ℝ)| + |p.2 - q.2| * |(x.2 : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ ‖p - q‖ * |(x.1 : ℝ)| + ‖p - q‖ * |(x.2 : ℝ)| := by gcongr
    _ = _ := by ring

/-- The Lipschitz constant of the clipped Green integrand. -/
@[expose] noncomputable def greenClipLip (w : LiquidHoneycombWeights) (δ : ℝ) (x : ℤ × ℤ) : ℝ :=
  δ⁻¹ * (|(x.1 : ℝ)| + |(x.2 : ℝ)|) +
    (δ⁻¹ ^ 2 + 2 * (w.a + w.b + w.c) ^ 2 * δ⁻¹ ^ 4) * (w.b + w.c)

theorem greenClipLip_nonneg (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ) (x : ℤ × ℤ) :
    0 ≤ greenClipLip w δ x := by
  have := w.b_pos; have := w.c_pos
  unfold greenClipLip
  positivity

theorem greenClip_sub_le (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ) (x : ℤ × ℤ)
    (p q : ℝ × ℝ) :
    ‖greenClip w δ x p - greenClip w δ x q‖ ≤ greenClipLip w δ x * ‖p - q‖ := by
  set φ := fun k : ℝ × ℝ => Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) with hφ
  have hφn : ∀ k, ‖φ k‖ = 1 := fun k => by
    simpa only [hφ, mul_comm] using Complex.norm_exp_ofReal_mul_I (k.1 * x.1 + k.2 * x.2)
  have he : greenClip w δ x p - greenClip w δ x q =
      clipRecip δ (kasteleynSymbol w p) * (φ p - φ q) +
        (clipRecip δ (kasteleynSymbol w p) - clipRecip δ (kasteleynSymbol w q)) * φ q := by
    simp only [greenClip]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hφn, mul_one]
  have h1 := norm_clipRecip_le_inv δ hδ (kasteleynSymbol w p)
  have h2 := norm_greenPhase_sub_le x p q
  have h3 := clipRecip_sub_le δ hδ (w.a + w.b + w.c) (kasteleynSymbol w p) (kasteleynSymbol w q)
    (kasteleynSymbol_norm_le w p) (kasteleynSymbol_norm_le w q)
  have h4 := kasteleynSymbol_norm_sub_le w p q
  have h5 : ‖clipRecip δ (kasteleynSymbol w p) - clipRecip δ (kasteleynSymbol w q)‖ ≤
      (δ⁻¹ ^ 2 + 2 * (w.a + w.b + w.c) ^ 2 * δ⁻¹ ^ 4) * ((w.b + w.c) * ‖p - q‖) :=
    h3.trans (mul_le_mul_of_nonneg_left h4 (by have := w.a_pos; positivity))
  have h6 : ‖clipRecip δ (kasteleynSymbol w p)‖ * ‖φ p - φ q‖ ≤
      δ⁻¹ * ((|(x.1 : ℝ)| + |(x.2 : ℝ)|) * ‖p - q‖) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  unfold greenClipLip
  nlinarith

theorem continuous_greenClip (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ) (x : ℤ × ℤ) :
    Continuous (greenClip w δ x) := by
  have : LipschitzWith ⟨greenClipLip w δ x, greenClipLip_nonneg w δ hδ x⟩ (greenClip w δ x) :=
    LipschitzWith.of_dist_le_mul (fun p q => by
      rw [dist_eq_norm, dist_eq_norm]; exact greenClip_sub_le w δ hδ x p q)
  exact this.continuous

/-- On the momentum square, the singular Green integrand is `exp (i k·x) / μ(k)`, with the value
`0` at the zeros of `μ`. -/
theorem freeGreenKernelIntegrand_of_mem (w : LiquidHoneycombWeights) (x : ℤ × ℤ) (k : ℝ × ℝ)
    (hk : k ∈ momentumSquare) :
    freeGreenKernelIntegrand w x k = (kasteleynSymbol w k)⁻¹ *
      Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) := by
  unfold freeGreenKernelIntegrand
  by_cases hμ : kasteleynSymbol w k = 0
  · simp [hk, hμ]
  · simp [hk, hμ, kasteleynReciprocal]

theorem freeGreenKernelIntegrand_of_not_mem (w : LiquidHoneycombWeights) (x : ℤ × ℤ) (k : ℝ × ℝ)
    (hk : k ∉ momentumSquare) : freeGreenKernelIntegrand w x k = 0 := by
  unfold freeGreenKernelIntegrand
  simp [hk]

theorem norm_greenClip_le (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ) (x : ℤ × ℤ)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    ‖greenClip w δ x k‖ ≤ ‖freeGreenKernelIntegrand w x k‖ := by
  rw [freeGreenKernelIntegrand_of_mem w x k hk]
  simp only [greenClip, norm_mul]
  have hn : ‖Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I (k.1 * x.1 + k.2 * x.2)
  rw [hn, mul_one, mul_one]
  exact norm_clipRecip_le δ hδ _

theorem norm_integrand_sub_greenClip_le (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ)
    (x : ℤ × ℤ) (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    ‖freeGreenKernelIntegrand w x k - greenClip w δ x k‖ ≤
      if ‖kasteleynSymbol w k‖ < δ then ‖(kasteleynSymbol w k)⁻¹‖ else 0 := by
  rw [freeGreenKernelIntegrand_of_mem w x k hk]
  have hn : ‖Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I (k.1 * x.1 + k.2 * x.2)
  have : (kasteleynSymbol w k)⁻¹ * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) -
      greenClip w δ x k = ((kasteleynSymbol w k)⁻¹ - clipRecip δ (kasteleynSymbol w k)) *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) := by
    simp only [greenClip]; ring
  rw [this, norm_mul, hn, mul_one]
  exact norm_inv_sub_clipRecip_le δ hδ _

/-- Lower bounds for the symbol: linear growth near each root, a positive constant away from both. -/
theorem kasteleynSymbol_lower_bounds (w : LiquidHoneycombWeights) :
    ∃ cL r cA : ℝ, 0 < cL ∧ 0 < r ∧ 0 < cA ∧ ∀ k ∈ momentumSquare,
      (momentumNorm (k - liquidRootPlus w) < r →
        cL * momentumNorm (k - liquidRootPlus w) ≤ ‖kasteleynSymbol w k‖) ∧
      (momentumNorm (k - liquidRootMinus w) < r →
        cL * momentumNorm (k - liquidRootMinus w) ≤ ‖kasteleynSymbol w k‖) ∧
      (r ≤ min (momentumNorm (k - liquidRootPlus w)) (momentumNorm (k - liquidRootMinus w)) →
        cA ≤ ‖kasteleynSymbol w k‖) := by
  obtain ⟨cSep, cJac, r, cLocal, cAway, _, _, hr, hcLocal, hcAway,
    _, _, hlocal, haway⟩ := fatPattern_uniformSimpleZeroBounds
      {pressureWeightCoordinates w} isCompact_singleton
  refine ⟨cLocal, r, cAway, hcLocal, hr, hcAway, ?_⟩
  intro k hk
  have hloc (s : Bool) (hd : momentumNorm (k - normalizedLiquidRoot
      (pressureWeightCoordinates w) s) < r) :
      cLocal * momentumNorm (k - normalizedLiquidRoot (pressureWeightCoordinates w) s) ≤
        ‖kasteleynSymbol w k‖ := by
    have h := hlocal (pressureWeightCoordinates w) (Set.mem_singleton _)
      s (k - normalizedLiquidRoot (pressureWeightCoordinates w) s) hd
    simp only [add_sub_cancel] at h
    exact h
  refine ⟨fun hd => hloc true hd, fun hd => hloc false hd, fun hd => ?_⟩
  apply haway (pressureWeightCoordinates w) (Set.mem_singleton _) k hk
  simp only [normalizedLiquidRootDistance]
  exact hd

/-- **Pointwise tail estimate.** There are `cL, cA > 0` such that for `0 < δ ≤ cA`, every point
`k` of the momentum square away from both zeros satisfies
`|1/μ(k) - clipRecip δ μ(k)| ≤ cL⁻¹ (d₊⁻¹ 1_{d₊ < δ / cL} + d₋⁻¹ 1_{d₋ < δ / cL})`, with `d_±` the
distances to the two zeros. -/
theorem norm_inv_sub_clipRecip_le_roots (w : LiquidHoneycombWeights) :
    ∃ cL cA : ℝ, 0 < cL ∧ 0 < cA ∧ ∀ δ : ℝ, 0 < δ → δ ≤ cA → ∀ k ∈ momentumSquare,
      0 < momentumNorm (k - liquidRootPlus w) → 0 < momentumNorm (k - liquidRootMinus w) →
      ‖(kasteleynSymbol w k)⁻¹ - clipRecip δ (kasteleynSymbol w k)‖ ≤
        cL⁻¹ * ((if momentumNorm (k - liquidRootPlus w) < δ / cL then
            (momentumNorm (k - liquidRootPlus w))⁻¹ else 0) +
          (if momentumNorm (k - liquidRootMinus w) < δ / cL then
            (momentumNorm (k - liquidRootMinus w))⁻¹ else 0)) := by
  obtain ⟨cL, r, cA, hcL, hr, hcA, hb⟩ := kasteleynSymbol_lower_bounds w
  refine ⟨cL, cA, hcL, hcA, ?_⟩
  intro δ hδ hδA k hk hp hm
  obtain ⟨hlp, hlm, haw⟩ := hb k hk
  have hmain := norm_inv_sub_clipRecip_le δ hδ (kasteleynSymbol w k)
  have hnn : 0 ≤ cL⁻¹ * ((if momentumNorm (k - liquidRootPlus w) < δ / cL then
            (momentumNorm (k - liquidRootPlus w))⁻¹ else 0) +
          (if momentumNorm (k - liquidRootMinus w) < δ / cL then
            (momentumNorm (k - liquidRootMinus w))⁻¹ else 0)) := by
    have : 0 ≤ (if momentumNorm (k - liquidRootPlus w) < δ / cL then
            (momentumNorm (k - liquidRootPlus w))⁻¹ else 0) :=
      ite_nonneg (inv_nonneg.mpr hp.le) le_rfl
    have : 0 ≤ (if momentumNorm (k - liquidRootMinus w) < δ / cL then
            (momentumNorm (k - liquidRootMinus w))⁻¹ else 0) :=
      ite_nonneg (inv_nonneg.mpr hm.le) le_rfl
    positivity
  by_cases hlt : ‖kasteleynSymbol w k‖ < δ
  · simp only [hlt, ↓reduceIte] at hmain
    refine hmain.trans ?_
    by_cases hz0 : kasteleynSymbol w k = 0
    · rw [hz0]; simpa using hnn
    · have hzpos : 0 < ‖kasteleynSymbol w k‖ := norm_pos_iff.mpr hz0
      rw [norm_inv]
      have hnotfar : ¬ r ≤ min (momentumNorm (k - liquidRootPlus w))
          (momentumNorm (k - liquidRootMinus w)) := fun h => by
        have := haw h
        linarith
      have hnear := min_lt_iff.mp (not_le.mp hnotfar)
      rcases hnear with hnear | hnear
      · have h1 := hlp hnear
        have hd : momentumNorm (k - liquidRootPlus w) < δ / cL := by
          rw [lt_div_iff₀ hcL]; linarith
        have h2 : ‖kasteleynSymbol w k‖⁻¹ ≤ cL⁻¹ * (momentumNorm (k - liquidRootPlus w))⁻¹ := by
          rw [← mul_inv]; exact inv_anti₀ (mul_pos hcL hp) h1
        refine h2.trans ?_
        simp only [hd, ↓reduceIte]
        have : 0 ≤ (if momentumNorm (k - liquidRootMinus w) < δ / cL then
            (momentumNorm (k - liquidRootMinus w))⁻¹ else 0) :=
          ite_nonneg (inv_nonneg.mpr hm.le) le_rfl
        have hc : 0 ≤ cL⁻¹ := inv_nonneg.mpr hcL.le
        nlinarith
      · have h1 := hlm hnear
        have hd : momentumNorm (k - liquidRootMinus w) < δ / cL := by
          rw [lt_div_iff₀ hcL]; linarith
        have h2 : ‖kasteleynSymbol w k‖⁻¹ ≤ cL⁻¹ * (momentumNorm (k - liquidRootMinus w))⁻¹ := by
          rw [← mul_inv]; exact inv_anti₀ (mul_pos hcL hm) h1
        refine h2.trans ?_
        simp only [hd, ↓reduceIte]
        have : 0 ≤ (if momentumNorm (k - liquidRootPlus w) < δ / cL then
            (momentumNorm (k - liquidRootPlus w))⁻¹ else 0) :=
          ite_nonneg (inv_nonneg.mpr hp.le) le_rfl
        have hc : 0 ≤ cL⁻¹ := inv_nonneg.mpr hcL.le
        nlinarith
  · simp only [hlt, ↓reduceIte] at hmain
    exact hmain.trans hnn

end TiltedIsing.Impl.Dimers

end
