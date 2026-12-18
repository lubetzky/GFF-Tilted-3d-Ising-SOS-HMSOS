-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-!
# Telescoping of the continuum reference shells

Finite shell windows telescope exactly to their two cumulative cutoff endpoints. This is the
multiplier-side identity in the distributional bridge of the reference Green kernel
(§5.7.3 [`sec:height-gaussianity`]; 5).
-/

@[expose] public section

open scoped BigOperators
open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The cumulative planar momentum cutoff at source scale `h`. -/
noncomputable def referenceDensityPlanarCumulativeCutoff (h : ℤ) (q : ℝ × ℝ) : ℝ :=
  honeycombShellCutoff ((2 : ℝ) ^ (-h) • q)

/-- The normalized inverse Fourier profile of the cumulative planar cutoff. This is the
approximate-identity profile denoted `φ_h` in the spatial shell identity. -/
noncomputable def referenceDensityPlanarCutoffProfile (h : ℤ) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation
    (fun q => (referenceDensityPlanarCumulativeCutoff h q : ℂ)) x

/-- The cutoff profiles have the exact two-dimensional approximate-identity scaling
`φ_h(x) = 2^(2h) φ_0(2^h x)`. -/
theorem referenceDensityPlanarCutoffProfile_rescale (h : ℤ) (x : ℝ × ℝ) :
    referenceDensityPlanarCutoffProfile h x =
      ((((2 : ℝ) ^ h) ^ 2 : ℝ) : ℂ) *
        referenceDensityPlanarCutoffProfile 0 ((2 : ℝ) ^ h • x) := by
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  have hscale : (2 : ℝ) ^ (-h) * s = 1 := by
    dsimp [s]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  have hcut (q : ℝ × ℝ) :
      referenceDensityPlanarCumulativeCutoff h (s • q) =
        referenceDensityPlanarCumulativeCutoff 0 q := by
    unfold referenceDensityPlanarCumulativeCutoff
    rw [smul_smul, hscale]
    simp
  rw [referenceDensityPlanarCutoffProfile,
    shellInverseFourierInterpolation_rescale
      (fun q => (referenceDensityPlanarCumulativeCutoff h q : ℂ)) s hs x]
  have hinner : (fun q : ℝ × ℝ =>
      (s : ℂ) * (referenceDensityPlanarCumulativeCutoff h (s • q) : ℂ)) =
      fun q => (s : ℂ) *
        (referenceDensityPlanarCumulativeCutoff 0 q : ℂ) := by
    funext q
    rw [hcut]
  rw [hinner]
  unfold referenceDensityPlanarCutoffProfile
  have hconst : shellInverseFourierInterpolation
      (fun q => (s : ℂ) * (referenceDensityPlanarCumulativeCutoff 0 q : ℂ))
      (s • x) = (s : ℂ) * shellInverseFourierInterpolation
        (fun q => (referenceDensityPlanarCumulativeCutoff 0 q : ℂ)) (s • x) := by
    unfold shellInverseFourierInterpolation
    rw [show (fun q : ℝ × ℝ =>
        (s : ℂ) * (referenceDensityPlanarCumulativeCutoff 0 q : ℂ) *
          Complex.exp (Complex.I * (momentumPairing q (s • x) : ℂ))) =
        fun q => (s : ℂ) *
          ((referenceDensityPlanarCumulativeCutoff 0 q : ℂ) *
            Complex.exp (Complex.I * (momentumPairing q (s • x) : ℂ))) by
          funext q
          ring]
    rw [integral_const_mul]
    simp only [RCLike.real_smul_eq_coe_mul]
    ring
  rw [hconst]
  dsimp [s]
  rw [Complex.ofReal_pow]
  ring

/-- The continuum shell cutoff is the difference of successive cumulative cutoffs. -/
theorem referenceDensityShellProfileCutoff_eq_cumulative_sub (h : ℤ) (q : ℝ × ℝ) :
    referenceDensityShellProfileCutoff h q =
      referenceDensityPlanarCumulativeCutoff h q -
        referenceDensityPlanarCumulativeCutoff (h - 1) q := by
  rfl

/-- Every finite interval of continuum shell multipliers telescopes to its endpoint cutoffs. -/
theorem referenceDensityShellProfileCutoff_sum_range (q : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellProfileCutoff (h₀ + (i : ℤ)) q) =
      referenceDensityPlanarCumulativeCutoff (h₀ + (n : ℤ) - 1) q -
        referenceDensityPlanarCumulativeCutoff (h₀ - 1) q := by
  induction n with
  | zero => simp [referenceDensityShellProfileCutoff_eq_cumulative_sub,
      referenceDensityPlanarCumulativeCutoff]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih,
        referenceDensityShellProfileCutoff_eq_cumulative_sub]
      rw [show h₀ + ((n + 1 : ℕ) : ℤ) - 1 = h₀ + (n : ℤ) by omega,
        show h₀ + (n : ℤ) - 1 = h₀ + (n : ℤ) - 1 by rfl]
      ring

/-- The finite sum of planar shell propagator symbols is the cutoff endpoint difference divided
by the chirality dispersion. The field quotient is totalized at zeros of the dispersion. -/
theorem referenceDensityShellProfilePropagator_sum_range
    (q : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) =
      (((referenceDensityPlanarCumulativeCutoff (h₀ + (n : ℤ) - 1) q -
        referenceDensityPlanarCumulativeCutoff (h₀ - 1) q : ℝ) : ℂ) /
          referenceDensityShellDispersion chirality q) := by
  simp_rw [referenceDensityShellProfilePropagator]
  rw [← Finset.sum_div]
  rw [← Complex.ofReal_sum]
  rw [referenceDensityShellProfileCutoff_sum_range]

/-- If the lower endpoint cutoff is zero and the upper endpoint cutoff is one, the finite shell
window has already reached the cutoff-removed chiral multiplier. -/
theorem referenceDensityShellProfilePropagator_sum_range_eq_inv_of_endpoints
    (q : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool)
    (hupper : referenceDensityPlanarCumulativeCutoff (h₀ + (n : ℤ) - 1) q = 1)
    (hlower : referenceDensityPlanarCumulativeCutoff (h₀ - 1) q = 0) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) =
        (referenceDensityShellDispersion chirality q)⁻¹ := by
  rw [referenceDensityShellProfilePropagator_sum_range q h₀ n chirality,
    hupper, hlower]
  simp

/-- Along the ultraviolet endpoint sequence, the cumulative planar cutoff is eventually one at
every fixed nonzero momentum. The statement is exact beyond a scale depending on the momentum,
since the cutoff is already one on the unit ball. -/
theorem referenceDensityPlanarCumulativeCutoff_eventually_one
    (q : ℝ × ℝ) :
    ∀ᶠ n : ℕ in atTop, referenceDensityPlanarCumulativeCutoff (n : ℤ) q = 1 := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)) using 1
    · funext n
      rw [show -(n : ℤ) = -((n : ℤ)) by rfl, zpow_neg, zpow_natCast]
      simp [one_div, inv_pow]
  have hnorm : Tendsto (fun n : ℕ =>
      momentumNorm (((2 : ℝ) ^ (-(n : ℤ))) • q)) atTop (𝓝 0) := by
    have hscale (n : ℕ) : momentumNorm (((2 : ℝ) ^ (-(n : ℤ))) • q) =
        (2 : ℝ) ^ (-(n : ℤ)) * momentumNorm q := by
      exact momentumNorm_scale q _ (zpow_pos (by norm_num) _)
    simp_rw [hscale]
    simpa using hpow.mul_const (momentumNorm q)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      momentumNorm (((2 : ℝ) ^ (-(n : ℤ))) • q) ≤ 1 := by
    filter_upwards [hnorm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    exact hn.le
  have heventually : ∀ᶠ n : ℕ in atTop,
      referenceDensityPlanarCumulativeCutoff (n : ℤ) q = 1 := by
    filter_upwards [hsmall] with n hn
    simpa [referenceDensityPlanarCumulativeCutoff] using
      honeycombShellCutoff_one _ hn
  exact heventually

/-- The cumulative planar cutoff tends to one at the ultraviolet endpoint. -/
theorem referenceDensityPlanarCumulativeCutoff_tendsto_one
    (q : ℝ × ℝ) :
    Tendsto (fun n : ℕ =>
      referenceDensityPlanarCumulativeCutoff (n : ℤ) q) atTop (𝓝 1) :=
  tendsto_nhds_of_eventually_eq (referenceDensityPlanarCumulativeCutoff_eventually_one q)

/-- Along the infrared endpoint sequence, the cumulative planar cutoff is eventually zero at
every fixed nonzero momentum. The cutoff vanishes outside the radius-two ball. -/
theorem referenceDensityPlanarCumulativeCutoff_eventually_zero
    (q : ℝ × ℝ) (hq : q ≠ (0, 0)) :
    ∀ᶠ n : ℕ in atTop, referenceDensityPlanarCumulativeCutoff (-(n : ℤ)) q = 0 := by
  have hqnorm : 0 < momentumNorm q := by
    by_contra hn
    have hz : momentumNorm q = 0 := le_antisymm (le_of_not_gt hn) (momentumNorm_nonneg q)
    have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by
      dsimp [momentumNorm] at hz
      have hs := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
      nlinarith
    have h₁ : q.1 = 0 := by nlinarith [sq_nonneg q.2]
    have h₂ : q.2 = 0 := by nlinarith [sq_nonneg q.1]
    exact hq (Prod.ext h₁ h₂)
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n : ℤ)) atTop atTop := by
    simpa only [zpow_natCast] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hnorm : Tendsto (fun n : ℕ =>
      momentumNorm (((2 : ℝ) ^ (n : ℤ)) • q)) atTop atTop := by
    have hscale (n : ℕ) : momentumNorm (((2 : ℝ) ^ (n : ℤ)) • q) =
        (2 : ℝ) ^ (n : ℤ) * momentumNorm q := by
      exact momentumNorm_scale q _ (zpow_pos (by norm_num) _)
    simp_rw [hscale]
    exact hpow.atTop_mul_const hqnorm
  have hlarge : ∀ᶠ n : ℕ in atTop,
      2 ≤ momentumNorm (((2 : ℝ) ^ (n : ℤ)) • q) :=
    hnorm.eventually (eventually_ge_atTop 2)
  have heventually : ∀ᶠ n : ℕ in atTop,
      referenceDensityPlanarCumulativeCutoff (-(n : ℤ)) q = 0 := by
    filter_upwards [hlarge] with n hn
    simpa [referenceDensityPlanarCumulativeCutoff] using
      honeycombShellCutoff_zero _ hn
  exact heventually

/-- The cumulative planar cutoff tends to zero at the infrared endpoint for every fixed nonzero
momentum. -/
theorem referenceDensityPlanarCumulativeCutoff_tendsto_zero
    (q : ℝ × ℝ) (hq : q ≠ (0, 0)) :
    Tendsto (fun n : ℕ =>
      referenceDensityPlanarCumulativeCutoff (-(n : ℤ)) q) atTop (𝓝 0) :=
  tendsto_nhds_of_eventually_eq (referenceDensityPlanarCumulativeCutoff_eventually_zero q hq)

/-- Finite consecutive continuum shells exhaust the reciprocal chiral multiplier pointwise away
from zero momentum. This is the exact endpoint limit of the telescoping shell sum. -/
theorem referenceDensityShellProfilePropagator_sum_symmetric_tendsto_inv
    (q : ℝ × ℝ) (hq : q ≠ (0, 0)) (chirality : Bool) :
    Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range (2 * n + 1),
        referenceDensityShellProfilePropagator (-(n : ℤ) + (i : ℤ)) chirality q)
      atTop (𝓝 (referenceDensityShellDispersion chirality q)⁻¹) := by
  have hD : referenceDensityShellDispersion chirality q ≠ 0 := by
    intro hz
    have hnorm := referenceDensityShellDispersion_norm chirality q
    rw [hz, norm_zero] at hnorm
    have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by
      dsimp [momentumNorm] at hnorm
      have hs := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
      nlinarith
    have h₁ : q.1 = 0 := by nlinarith [sq_nonneg q.2]
    have h₂ : q.2 = 0 := by nlinarith [sq_nonneg q.1]
    exact hq (Prod.ext h₁ h₂)
  have hlow : ∀ᶠ n : ℕ in atTop,
      referenceDensityPlanarCumulativeCutoff (-(n : ℤ) - 1) q = 0 := by
    have h := referenceDensityPlanarCumulativeCutoff_eventually_zero q hq
    have hshifted : ∀ᶠ n : ℕ in atTop,
        referenceDensityPlanarCumulativeCutoff (-(n + 1 : ℕ) : ℤ) q = 0 :=
      (tendsto_add_atTop_nat 1).eventually h
    filter_upwards [hshifted] with n hn
    have hnormal : referenceDensityPlanarCumulativeCutoff
        (-1 + -(n : ℤ)) q = 0 := by simpa [Nat.cast_add] using hn
    have hindex : (-1 : ℤ) + -(n : ℤ) = -(n : ℤ) - 1 := by omega
    rw [hindex] at hnormal
    exact hnormal
  have hhigh : ∀ᶠ n : ℕ in atTop,
      referenceDensityPlanarCumulativeCutoff (n : ℤ) q = 1 :=
    referenceDensityPlanarCumulativeCutoff_eventually_one q
  have heventually : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (2 * n + 1),
        referenceDensityShellProfilePropagator (-(n : ℤ) + (i : ℤ)) chirality q) =
          (referenceDensityShellDispersion chirality q)⁻¹ := by
    filter_upwards [hhigh, hlow] with n hhighn hlown
    have hsum := referenceDensityShellProfilePropagator_sum_range q
      (-(n : ℤ)) (2 * n + 1) chirality
    have hup : -(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ) - 1 = n := by omega
    rw [hsum, hup, hhighn, hlown]
    simp
  exact tendsto_nhds_of_eventually_eq heventually

/-! ### Supporting statement — finite-shell momentum endpoint limit

```lean
theorem referenceDensityShellProfilePropagator_sum_symmetric_tendsto_inv
    (q : ℝ × ℝ) (hq : q ≠ (0, 0)) (chirality : Bool) :
    Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range (2 * n + 1),
        referenceDensityShellProfilePropagator (-(n : ℤ) + (i : ℤ)) chirality q)
      atTop (𝓝 (referenceDensityShellDispersion chirality q)⁻¹)
```

- Momentum and noncollision: `q` and `hq` select a nonzero planar momentum.
- Chirality: `chirality` selects the complex linear dispersion.
- Shell window: `n` includes every scale from `-n` through `n`.
- Conclusion: the finite multiplier sum is eventually the reciprocal dispersion, by the two
  cutoff endpoint limits and finite telescoping.
 -/

/-! ### Continuum shell multiplier telescope

```lean
theorem referenceDensityShellProfilePropagator_sum_range_eq_inv_of_endpoints
    (q : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool)
    (hupper : referenceDensityPlanarCumulativeCutoff (h₀ + (n : ℤ) - 1) q = 1)
    (hlower : referenceDensityPlanarCumulativeCutoff (h₀ - 1) q = 0) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) =
        (referenceDensityShellDispersion chirality q)⁻¹
```

- Momentum and chirality: `q` and `chirality` select the planar multiplier.
- The quotient uses Lean's totalized field inverse, so the endpoint identity is unconditional.
- Shell window: `h₀` and `n` specify the finite consecutive scale interval.
- Endpoint conditions: `hupper` and `hlower` say the cumulative cutoffs reach one and zero.
- Conclusion: the window sum is exactly the full reciprocal dispersion.
 -/

end TiltedIsing.Impl.RG
