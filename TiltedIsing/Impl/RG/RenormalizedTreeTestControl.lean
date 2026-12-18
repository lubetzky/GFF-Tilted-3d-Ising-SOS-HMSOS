-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeAmplitude
public import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Tactic

/-!
# Polynomial tests for nested prescribed-history contractions

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: endpoint kernels must act on coupled spatial tests, not
only on individual Fourier phases. The lemmas here control the actual
dual Taylor subtraction on smooth tests of temperate growth. In particular
the first endpoint sum converges for such a test before any interchange
of the spatial sums is made. These are test-space lemmas, not the claimed
whole-tree short-memory estimate.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Collapsing an ordered position tuple does not increase its product norm. -/
theorem renormalizedCollapsed_norm_le {k : ℕ}
    (x : RenormalizedPositions (k + 1)) : ‖renormalizedCollapsed x‖ ≤ ‖x‖ := by
  apply pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.2
  intro i
  exact norm_le_pi_norm x 0

/-- The path derivative in the quadratic subtraction is the derivative
of the actual coupled test, applied to the relative-position direction.
No factorization of that test is used (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedTaylorPath_deriv {k : ℕ}
    (F : RenormalizedTest (k + 1)) (hF : Differentiable ℝ F)
    (x : RenormalizedPositions (k + 1)) :
    deriv (fun t => F (renormalizedTaylorPath x t)) 0 =
      fderiv ℝ F (renormalizedCollapsed x) (x - renormalizedCollapsed x) := by
  have hp : HasDerivAt (fun t : ℝ =>
      renormalizedCollapsed x + t • (x - renormalizedCollapsed x))
      (x - renormalizedCollapsed x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (x - renormalizedCollapsed x)).const_add (renormalizedCollapsed x)
  have hf : HasFDerivAt F (fderiv ℝ F (renormalizedCollapsed x))
      (renormalizedCollapsed x + (0 : ℝ) • (x - renormalizedCollapsed x)) := by
    simpa using (hF (renormalizedCollapsed x)).hasFDerivAt
  have hc := hf.comp_hasDerivAt 0 hp
  have heq : (fun t : ℝ => renormalizedCollapsed x + t • (x - renormalizedCollapsed x)) =
      renormalizedTaylorPath x := by
    funext t i
    rfl
  simpa only [Function.comp_def, heq] using hc.deriv

/-- A polynomial value and first-derivative bound controls the actual
dual R for every ordered label tuple and every field degree. This is a
growth bound; the sharper small-momentum Taylor gains are separate. -/
theorem renormalizedTestRemainder_polynomial_bound
    {n r : ℕ} (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (hF : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ r)
    (hd : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ r)
    (x : RenormalizedPositions n) :
    ‖renormalizedTestRemainder n α F x‖ ≤
      4 * C * (1 + ‖x‖) ^ (r + 1) := by
  have hw : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hp : (1 + ‖x‖) ^ r ≤ (1 + ‖x‖) ^ (r + 1) :=
    pow_le_pow_right₀ hw (Nat.le_succ r)
  have hplain := (hv x).trans (mul_le_mul_of_nonneg_left hp hC)
  have hsmall : C * (1 + ‖x‖) ^ (r + 1) ≤
      4 * C * (1 + ‖x‖) ^ (r + 1) := by
    nlinarith [mul_nonneg hC (pow_nonneg (by linarith : 0 ≤ 1 + ‖x‖) (r + 1))]
  rcases n with (_ | (_ | (_ | (_ | (_ | n)))))
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hplain.trans hsmall
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hplain.trans hsmall
  · by_cases hα : InfraredQuadraticLabels α
    · have hcol := renormalizedCollapsed_norm_le x
      have hvcol : ‖F (renormalizedCollapsed x)‖ ≤ C * (1 + ‖x‖) ^ r :=
        (hv _).trans (by gcongr)
      have hdcol : ‖fderiv ℝ F (renormalizedCollapsed x)‖ ≤ C * (1 + ‖x‖) ^ r :=
        (hd _).trans (by gcongr)
      have hdir : ‖x - renormalizedCollapsed x‖ ≤ 2 * ‖x‖ :=
        (norm_sub_le _ _).trans (by linarith)
      have hder : ‖deriv (fun t => F (renormalizedTaylorPath x t)) 0‖ ≤
          2 * C * (1 + ‖x‖) ^ (r + 1) := by
        rw [renormalizedTaylorPath_deriv F hF x]
        calc
          _ ≤ ‖fderiv ℝ F (renormalizedCollapsed x)‖ * ‖x - renormalizedCollapsed x‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * (1 + ‖x‖) ^ r) * (2 * ‖x‖) :=
            mul_le_mul hdcol hdir (norm_nonneg _) (by positivity)
          _ ≤ 2 * C * (1 + ‖x‖) ^ (r + 1) := by
            rw [pow_succ]
            nlinarith [mul_nonneg hC (pow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) r)]
      simp only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
      calc
        _ ≤ ‖F x‖ + (‖F (renormalizedCollapsed x)‖ +
            ‖deriv (fun t => F (renormalizedTaylorPath x t)) 0‖) :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by
          have hvcol' := hvcol.trans (mul_le_mul_of_nonneg_left hp hC)
          linarith
    · simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα] using hplain.trans hsmall
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hplain.trans hsmall
  · by_cases hα : Function.Injective α
    · have hcol := renormalizedCollapsed_norm_le x
      have hvcol : ‖F (renormalizedCollapsed x)‖ ≤ C * (1 + ‖x‖) ^ (r + 1) :=
        (hv _).trans ((by gcongr : C * (1 + ‖renormalizedCollapsed x‖) ^ r ≤
          C * (1 + ‖x‖) ^ r).trans (mul_le_mul_of_nonneg_left hp hC))
      simpa only [renormalizedTestRemainder, renormalizedTestLocalization, hα, ite_true]
        using (norm_sub_le (F x) (F (renormalizedCollapsed x))).trans
          (by linarith : ‖F x‖ + ‖F (renormalizedCollapsed x)‖ ≤
            4 * C * (1 + ‖x‖) ^ (r + 1))
    · simpa [renormalizedTestRemainder, renormalizedTestLocalization, hα] using hplain.trans hsmall
  · simpa [renormalizedTestRemainder, renormalizedTestLocalization] using hplain.trans hsmall

/-- Temperate tests have a uniform polynomial envelope for the actual
dual remainder. The input controls derivatives of the test, not a
contracted amplitude (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedTestRemainder_temperate_bound
    {n : ℕ} (α : Fin n → Fin 4) (F : RenormalizedTest n)
    (hF : Function.HasTemperateGrowth F) :
    ∃ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖renormalizedTestRemainder n α F x‖ ≤ C * (1 + ‖x‖) ^ r := by
  obtain ⟨r, C, hC, h⟩ := hF.norm_iteratedFDeriv_le_uniform 1
  refine ⟨r + 1, 4 * C, by positivity, ?_⟩
  apply renormalizedTestRemainder_polynomial_bound α F (hF.1.differentiable (by simp)) hC
  · intro x
    simpa using h 0 (by omega) x
  · intro x
    simpa only [norm_iteratedFDeriv_one] using h 1 le_rfl x

end TiltedIsing.Impl.RG
