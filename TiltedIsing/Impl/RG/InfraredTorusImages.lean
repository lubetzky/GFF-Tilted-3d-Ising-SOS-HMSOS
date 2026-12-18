-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Uniform image sums above the finite-volume stopping scale

The supremum-bound argument in the proof of Corollary 5.35 [`cor:infrared-torus`]. The result is uniform
in arbitrary unit-modulus image phases, so in particular in every
unitary boundary character. A closest lift gives the torus distance.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Image summation preserves stretched-exponential decay whenever
`n s ≥ c_*`. `b n` is the lower bound on the period-basis map, and
`x` is a closest lift of its torus class.

This is the image-summation part of `cor:infrared-torus`; discrete
Fourier counting and the torus Gram representation are separate steps.
-/
theorem infraredTorus_image_sum_bound
    {E : Type*} [NormedAddCommGroup E]
    (a b cstar : ℝ) (ha : 0 < a) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (period : ℤ × ℤ → E) (n s A : ℝ),
      0 < n → 0 < s → 0 ≤ A → cstar ≤ n * s →
      (∀ z : ℤ × ℤ, b * n * momentumNorm (z.1, z.2) ≤ ‖period z‖) →
      ∀ x : E, (∀ z, ‖x‖ ≤ ‖x + period z‖) →
      ∀ (phase : ℤ × ℤ → ℂ) (f : E → ℂ),
        (∀ z, ‖phase z‖ = 1) →
        (∀ y, ‖f y‖ ≤ A * Real.exp (-a * Real.sqrt (s * ‖y‖))) →
        Summable (fun z => phase z * f (x + period z)) ∧
        ‖∑' z, phase z * f (x + period z)‖ ≤
          C * A * Real.exp (-(a / 2) * Real.sqrt (s * ‖x‖)) := by
  let σ := b * cstar / 2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨C, hC, hsum⟩ := infrared_exp_sqrt_lattice_sum (a / 2) σ (by positivity) hσ
  obtain ⟨hseries, hmass⟩ := hsum σ hσ le_rfl
  refine ⟨C / σ ^ 2, by positivity, ?_⟩
  intro period n s A hn hs hA hns hperiod x hmin phase f hphase hf
  let e := Real.exp (-(a / 2) * Real.sqrt (s * ‖x‖))
  let g := fun z : ℤ × ℤ => Real.exp (-(a / 2) * Real.sqrt (σ * momentumNorm (z.1, z.2)))
  have hdom (z : ℤ × ℤ) : ‖phase z * f (x + period z)‖ ≤ A * e * g z := by
    have htri : ‖period z‖ ≤ ‖x + period z‖ + ‖x‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (x + period z) x
    have hper : b * n * momentumNorm (z.1, z.2) / 2 ≤ ‖x + period z‖ := by
      linarith [hperiod z, hmin z]
    have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmin z) hs.le)
    have h₂ : Real.sqrt (σ * momentumNorm (z.1, z.2)) ≤
        Real.sqrt (s * ‖x + period z‖) := by
      apply Real.sqrt_le_sqrt
      have hmult := mul_le_mul_of_nonneg_right hns (mul_nonneg hb.le
        (momentumNorm_nonneg ((z.1 : ℝ), (z.2 : ℝ))))
      have hper' := mul_le_mul_of_nonneg_left hper hs.le
      dsimp [σ]
      nlinarith
    have hexp : Real.exp (-a * Real.sqrt (s * ‖x + period z‖)) ≤ e * g z := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [norm_mul, hphase z, one_mul]
    exact (hf _).trans ((mul_le_mul_of_nonneg_left hexp hA).trans_eq (by ring))
  have hmajor : Summable (fun z => A * e * g z) := hseries.mul_left (A * e)
  have habs : Summable (fun z => ‖phase z * f (x + period z)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨habs.of_norm, (norm_tsum_le_tsum_norm habs).trans ?_⟩
  calc
    _ ≤ ∑' z, A * e * g z := habs.tsum_le_tsum hdom hmajor
    _ = A * e * ∑' z, g z := tsum_mul_left
    _ ≤ A * e * (C / σ ^ 2) := mul_le_mul_of_nonneg_left hmass (by dsimp [e]; positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG
