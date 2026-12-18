-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Summation of the branching part

When lambda times the input norm is at most one, the
actual higher-input series has pre-trimming norm at most twice
lambda times the square of that input norm. This consumes the exact
`OneStepNormEstimate` proposition, without an asserted vertex bound.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Scalar coefficient estimate with the original factorial reserve
and the exponential-series degree suppression retained. -/
theorem jetBranchingCoefficient_mul_pow_le (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hsmall : lam * x ≤ 1) (r : ℕ) :
    (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
      ((2 : ℝ) ^ (r + 2))⁻¹) * x ^ (r + 2) ≤ lam * x ^ 2 * ((1 : ℝ) / 2) ^ r := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hd : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ) := by
    push_cast
    nlinarith
  have hfour : 4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) ≤ (4 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hp : (lam * x) ^ r ≤ 1 := pow_le_one₀ (mul_nonneg hlam hx) hsmall
  calc
    _ ≤ (4 * lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * x ^ (r + 2) := by
      gcongr
    _ = (lam * x ^ 2 * ((1 : ℝ) / 2) ^ r) * (lam * x) ^ r := by
      simp only [pow_add, pow_one, pow_two, mul_pow, div_pow, one_pow, inv_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hp

/-- The complete nonnegative scalar degree series has quadratic size. -/
theorem jetBranchingSeries_le (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hsmall : lam * x ≤ 1) :
    (∑' r : ℕ, ENNReal.ofReal
      ((4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ))) *
        lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
          (ENNReal.ofReal x) ^ (r + 2)) ≤ ENNReal.ofReal (2 * lam * x ^ 2) := by
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (lam * x ^ 2 * ((1 : ℝ) / 2) ^ r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (jetBranchingCoefficient_mul_pow_le lam x hlam hx hsmall r)
    _ = ENNReal.ofReal (lam * x ^ 2) * ∑' r : ℕ, (2⁻¹ : ENNReal) ^ r := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _ = _ := by
      rw [ENNReal.tsum_geometric_two]
      rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam * x ^ 2)]
      congr 1
      ring

/-- The nonlinear integration estimate on the actual jet-kernel
series, conditional exactly on the datum-summed proposition. -/
theorem JetKernelIntegration.branchingPart_quadratic_bound_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    ((G.branchingPart h V).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  apply (G.branchingPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
    hA hζ hreserve V).trans
  apply le_trans _ (jetBranchingSeries_le (c₁ / cΓ) x hlam hx hsmall)
  apply ENNReal.tsum_le_tsum
  intro r
  exact mul_le_mul le_rfl (pow_le_pow_left' hV (r + 2)) bot_le bot_le

/-- The same bound controls the sum of the actual datum norms before
they are summed into kernels. In particular it proves convergence,
rather than merely bounding a potentially undefined complex sum. -/
theorem JetKernelIntegration.branchingDatumSeries_bound_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' r : ℕ, ∑' a : G.branchingDatum h (r + 2),
      (((G.branching h (r + 2) a (fun _ => V)).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  apply le_trans _ (jetBranchingSeries_le (c₁ / cΓ) x hlam hx hsmall)
  apply ENNReal.tsum_le_tsum
  intro r
  have hh := (hA hζ hreserve).1 (r + 2) (by omega) (fun _ => V)
  simp only [show r + 2 - 1 = r + 1 from by omega,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul le_rfl (pow_le_pow_left' hV (r + 2)) bot_le bot_le)

/-- Absolute convergence of every coefficient of the full branching
series, summed jointly over the input count and the integration datum. -/
theorem JetKernelIntegration.branching_coefficient_summable_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ) :
    Summable (fun ra : (Σ r : ℕ, G.branchingDatum h (r + 2)) =>
      (((G.branching h (ra.1 + 2) ra.2 (fun _ => V)).smul
        ((Nat.factorial (ra.1 + 2) : ℂ)⁻¹)).normalize ζ).value (n + 2) a y) := by
  apply JetKernel.coefficient_summable_of_sum_pretrimNorm_lt_top _ κ ρ s hκ hρ hs _ n a y
  apply lt_of_le_of_lt (b := ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2)) _
    ENNReal.ofReal_lt_top
  rw [ENNReal.tsum_sigma']
  exact
    G.branchingDatumSeries_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
      hA hζ hreserve V x hx hV hlam hsmall

end TiltedIsing.Impl.RG
