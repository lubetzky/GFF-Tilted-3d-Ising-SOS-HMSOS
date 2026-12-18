-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderJets
import Mathlib.Tactic

/-! # Uniform jets of the linear comparison denominator -/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The scale-normalized linear dispersion is exactly the actual tangent
map on the whole carrier. -/
theorem normalizedRescaledLinearDispersion_eq (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : normalizedRescaledLinearDispersion D j flavor = linearDispersion D flavor := by
  funext q
  have hs : (infraredScale D j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (by simp [infraredScale, D.dStar.property]))
  simp only [normalizedRescaledLinearDispersion, linearDispersion]
  change D.differential flavor (infraredScale D j • q) / (infraredScale D j : ℂ) = _
  rw [map_smul, RCLike.real_smul_eq_coe_mul]
  field_simp
  exact mul_comm _ _

/-- A single positive linear denominator lower bound applies on the
common annulus before any scale or flavor is chosen. -/
theorem linearDispersion_uniform_lower (D : InfraredShellData) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ flavor q,
      1 / 2 ≤ momentumNorm q → momentumNorm q ≤ 2 → δ ≤ ‖linearDispersion D flavor q‖ := by
  obtain ⟨c, hlower⟩ := local_and_linear_dispersion_lower_bound D
  refine ⟨c.1 / 2, half_pos c.property, ?_⟩
  intro flavor q hlo hhi
  let s := infraredScale D 0
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hsnorm : momentumNorm (s • q) = s * momentumNorm q := momentumNorm_scale q s hs
  have hchart : momentumNorm (s • q) ≤ 4 * D.dStar.1 := by
    rw [hsnorm]
    have hs' : s ≤ D.dStar.1 := infraredScale_le_dStar D 0
    nlinarith [mul_le_mul_of_nonneg_left hhi hs.le, D.dStar.property]
  have h := (hlower flavor (s • q) hchart).2
  rw [hsnorm, linearDispersion, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h
  change c.1 / 2 ≤ ‖D.differential flavor q‖
  have h' : c.1 * momentumNorm q ≤ ‖D.differential flavor q‖ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlo c.property.le]

/-- Linear maps have uniform Gevrey-2 derivative bounds on the fixed
ball, with only orders zero and one contributing. -/
theorem linearDispersion_uniform_derivatives (D : InfraredShellData) :
    ∃ A : ℝ, 0 < A ∧ ∀ flavor q, momentumNorm q ≤ 2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (linearDispersion D flavor) q‖ ≤
        A * (Nat.factorial n : ℝ) ^ 2 := by
  let A := 1 + ∑ flavor : Fin 2, 2 * ‖D.differential flavor‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hb (flavor : Fin 2) : 2 * ‖D.differential flavor‖ ≤ A := by
    have h := Finset.single_le_sum (f := fun flavor : Fin 2 => 2 * ‖D.differential flavor‖)
      (fun _ _ => by positivity) (Finset.mem_univ flavor)
    dsimp [A]
    linarith
  refine ⟨A, hA, ?_⟩
  intro flavor q hq n
  have hq' := (momentumProductNorm_le q).trans hq
  change ‖iteratedFDeriv ℝ n (D.differential flavor) q‖ ≤ _
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    exact ((D.differential flavor).le_opNorm q).trans (by nlinarith [hb flavor, norm_nonneg (D.differential flavor)])
  rcases n with _ | n
  · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one,
      (D.differential flavor).fderiv]
    norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
    nlinarith [hb flavor, norm_nonneg (D.differential flavor)]
  · have hz := infrared_iteratedFDeriv_sub_linear_high
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))) (D.differential flavor) n q
    have hn : ‖iteratedFDeriv ℝ (n + 2) (D.differential flavor) q‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
      rw [show fderiv ℝ (⇑(D.differential flavor)) = (fun _ => D.differential flavor) by
        funext y; exact (D.differential flavor).fderiv]
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    simpa only [show n + 1 + 1 = n + 2 by omega, hn] using
      (show (0 : ℝ) ≤ A * (Nat.factorial (n + 2) : ℝ) ^ 2 by positivity)

/-- Uniform actual coordinate reciprocal jets for the linear comparison. -/
theorem linearDispersion_inverse_uniform_jets (D : InfraredShellData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ flavor q,
      1 / 2 ≤ momentumNorm q → momentumNorm q ≤ 2 → ∀ a b : ℕ,
      ‖shellMultiPartial (fun y => (linearDispersion D flavor y)⁻¹) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, hA, hb⟩ := linearDispersion_uniform_derivatives D
  obtain ⟨δ, hδ, hlower⟩ := linearDispersion_uniform_lower D
  refine ⟨δ⁻¹, 4 * (1 + δ⁻¹ * A), by positivity, by positivity, ?_⟩
  intro flavor q hlo hhi
  let f := linearDispersion D flavor
  let U := {y | f y ≠ 0}
  have hf : ContDiff ℝ ∞ f := (D.differential flavor).contDiff
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hq : q ∈ U := norm_pos_iff.mp (hδ.trans_le (hlower flavor q hlo hhi))
  have h := shellMultiPartial_inverse_gevreyTwo hU hf.contDiffOn (fun _ hx => hx)
    q hq δ A 1 hδ hA zero_lt_one (hlower flavor q hlo hhi)
    (fun a b => (shellMultiPartial_norm_le_iteratedFDeriv hU hf.contDiffOn q hq a b).trans
      (by simpa only [one_pow, mul_one] using hb flavor q hhi (a + b)))
  simpa only [mul_one, one_mul] using h

end TiltedIsing.Impl.RG
