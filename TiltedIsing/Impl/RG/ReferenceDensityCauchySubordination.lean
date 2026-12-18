-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Heat-kernel subordination for the chiral multiplier

The scalar Laplace representation of the reciprocal chiral Dirac symbol is the momentum-side
subordination identity used in the Cauchy-kernel identification (§5.7.3 [`sec:height-gaussianity`]). This module records that identity with the normalization of
`referenceDensityShellDispersion`.
-/

@[expose] public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

/-- The scalar heat-time integral is the reciprocal squared momentum radius. -/
theorem referenceDensityCauchy_subordination_laplace (r : ℝ) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, Complex.exp (-(s : ℂ) * (r : ℂ) ^ 2)) =
      ((r : ℂ) ^ 2)⁻¹ := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpowre : ((r : ℂ) ^ 2).re = r ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have ha : (-(r : ℂ) ^ 2).re < 0 := by
    rw [Complex.neg_re, hpowre]
    exact neg_neg_of_pos hr2
  have hfun : (fun s : ℝ => Complex.exp (-(s : ℂ) * (r : ℂ) ^ 2)) =
      fun s : ℝ => Complex.exp (-(r : ℂ) ^ 2 * (s : ℂ)) := by
    funext s
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex_Ioi (a := -(r : ℂ) ^ 2) ha 0]
  simp [Complex.ofReal_pow, hr2.ne']

/-- The spatial heat-time integral appearing after Fourier transforming the Gaussian. -/
theorem referenceDensityCauchy_heatTime_integral (r : ℝ) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, Real.exp (-(r ^ 2 / (4 * s))) / s ^ 2) = 4 / r ^ 2 := by
  let a : ℝ := r ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hchange := integral_comp_rpow_Ioi
    (g := fun t : ℝ => Real.exp (-a * t)) (p := (-1 : ℝ)) (by norm_num)
  have hleft :
      (∫ s : ℝ in Ioi 0, Real.exp (-(r ^ 2 / (4 * s))) / s ^ 2) =
        ∫ s : ℝ in Ioi 0,
          (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) * Real.exp (-a * s ^ (-1 : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hspos : 0 < s := hs
    have hrpow : s ^ ((-1 : ℝ) - 1) = s⁻¹ ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hspos.le]
      norm_num [Real.rpow_natCast]
    have hsrecip : s ^ (-1 : ℝ) = s⁻¹ := Real.rpow_neg_one s
    dsimp [a]
    rw [hrpow, hsrecip]
    norm_num
    have hexp : -(r ^ 2 / (4 * s)) = -(r ^ 2 / 4) * s⁻¹ := by
      field_simp
    rw [hexp]
    field_simp
  
  calc
    (∫ s : ℝ in Ioi 0, Real.exp (-(r ^ 2 / (4 * s))) / s ^ 2) =
        ∫ s : ℝ in Ioi 0,
          (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) * Real.exp (-a * s ^ (-1 : ℝ)) := hleft
    _ = ∫ t : ℝ in Ioi 0, Real.exp (-a * t) := hchange
    _ = 1 / a := by
      rw [integral_exp_mul_Ioi (a := -a) (by linarith) 0]
      simp
    _ = 4 / r ^ 2 := by dsimp [a]; field_simp

/-! ### Spatial heat-time integral

```lean
theorem referenceDensityCauchy_heatTime_integral (r : ℝ) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, Real.exp (-(r ^ 2 / (4 * s))) / s ^ 2) = 4 / r ^ 2
```

- Radius: `r` is positive by `hr`.
- Conclusion: the heat-time integral evaluates to `4/r²`, by the change of variables `t=1/s`
  and the exponential integral on `(0,∞)`.
 -/

/-- Away from zero momentum, the inverse chiral dispersion is its heat-time subordination
integral. The numerator is the conjugate symbol and the Gaussian exponent uses the Euclidean
momentum radius. -/
theorem referenceDensityShellDispersion_inv_eq_subordination
    (chirality : Bool) (q : ℝ × ℝ) (hq : q ≠ (0, 0)) :
    (referenceDensityShellDispersion chirality q)⁻¹ =
      ∫ s : ℝ in Ioi 0,
        star (referenceDensityShellDispersion chirality q) *
          Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2) := by
  have hqnorm : 0 < momentumNorm q := by
    by_contra hn
    have hz : momentumNorm q = 0 := le_antisymm (le_of_not_gt hn)
      (momentumNorm_nonneg q)
    apply hq
    have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by
      dsimp [momentumNorm] at hz
      have hs := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
      nlinarith
    have h₁ : q.1 = 0 := by nlinarith [sq_nonneg q.2]
    have h₂ : q.2 = 0 := by nlinarith [sq_nonneg q.1]
    exact Prod.ext h₁ h₂
  have hD : referenceDensityShellDispersion chirality q ≠ 0 := by
    intro h
    have hnorm := referenceDensityShellDispersion_norm chirality q
    rw [h, norm_zero] at hnorm
    exact hqnorm.ne' hnorm.symm
  have hnormsq :
      referenceDensityShellDispersion chirality q *
          star (referenceDensityShellDispersion chirality q) =
        ((momentumNorm q : ℝ) ^ 2 : ℂ) := by
    have hnorm := referenceDensityShellDispersion_norm chirality q
    calc
      _ = star (referenceDensityShellDispersion chirality q) *
          referenceDensityShellDispersion chirality q := by ring
      _ = (Complex.normSq (referenceDensityShellDispersion chirality q) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self]
        simp [Complex.star_def, mul_comm]
      _ = ((‖referenceDensityShellDispersion chirality q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_norm_sq]
      _ = _ := by rw [hnorm]; norm_cast
  have hLap := referenceDensityCauchy_subordination_laplace
    (momentumNorm q) hqnorm
  have hscale :
      (∫ s : ℝ in Ioi 0,
        star (referenceDensityShellDispersion chirality q) *
          Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2)) =
        star (referenceDensityShellDispersion chirality q) *
          (∫ s : ℝ in Ioi 0,
            Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2)) := by
    rw [integral_const_mul]
  calc
    (referenceDensityShellDispersion chirality q)⁻¹ =
        star (referenceDensityShellDispersion chirality q) /
          ((momentumNorm q : ℝ) ^ 2 : ℂ) := by
      rw [← hnormsq]
      field_simp [hD]
    _ = star (referenceDensityShellDispersion chirality q) *
        (∫ s : ℝ in Ioi 0,
          Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2)) := by
      rw [hLap]
      ring
    _ = _ := hscale.symm

/-! ### Momentum-side heat-kernel subordination

```lean
theorem referenceDensityShellDispersion_inv_eq_subordination
    (chirality : Bool) (q : ℝ × ℝ) (hq : q ≠ (0, 0)) :
    (referenceDensityShellDispersion chirality q)⁻¹ =
      ∫ s : ℝ in Ioi 0,
        star (referenceDensityShellDispersion chirality q) *
          Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2)
```

- Chirality: `chirality` selects the source's chiral Dirac symbol.
- Momentum: `q` is any nonzero real planar momentum.
- Nonzero premise: `hq` excludes the zero momentum where the reciprocal symbol is totalized.
- Conclusion: the reciprocal symbol equals the conjugate-symbol heat-time integral with the
  Euclidean-radius Gaussian.
 -/

end TiltedIsing.Impl.RG
