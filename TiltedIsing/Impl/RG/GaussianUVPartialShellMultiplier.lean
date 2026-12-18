-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
import Mathlib.Tactic

/-!
# The real-offset Gaussian partial-shell multiplier

This is the actual continuum multiplier R2, at the selected GMT20
profile and chiral dispersion. The elementary support and pointwise bounds
are uniform in the fractional offset. The Fourier envelope, periodization,
weighted integral, and Gram estimates remain separate R2 obligations.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters

/-- The annular cutoff difference at depth `j + θ`, with `j` an integer
depth and `θ ∈ [0,1]`. -/
noncomputable def packet8GaussianPartialShellCutoff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let P := packet7C3Parameters D
  P.chi (Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm p) -
    P.chi (Real.rpow 2 (-(j : ℝ)) * momentumNorm p)

/-- The chiral multiplier whose inverse Fourier transform is the R2
partial-shell kernel. -/
noncomputable def packet8GaussianPartialShellMultiplier
    (D : AdaptedInfraredCutoffData) (j : ℕ) (θ : ℝ) (ω : Bool) (p : ℝ × ℝ) : ℂ :=
  (packet8GaussianPartialShellCutoff D j θ p : ℂ) /
    referenceDensityShellDispersion ω p

private theorem packet8PartialShellScale_pos (j : ℕ) :
    0 < Real.rpow 2 (-(j : ℝ)) :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem packet8PartialShellOffset_pos (θ : ℝ) :
    0 < Real.rpow 2 (-θ) :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem packet8PartialShellScale_offset (j : ℕ) (θ : ℝ) :
    Real.rpow 2 (-(j : ℝ) - θ) =
      Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (-θ) := by
  change (2 : ℝ) ^ (-(j : ℝ) - θ) =
    (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-θ)
  rw [show -(j : ℝ) - θ = -(j : ℝ) + -θ by ring, Real.rpow_add (by norm_num)]

private theorem packet8PartialShellOffset_le_one {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.rpow 2 (-θ) ≤ 1 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
    (show -θ ≤ 0 by linarith)
  simpa using h

private theorem packet8PartialShellOffset_half_le_one {θ : ℝ} (hθ : θ ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.rpow 2 (-θ) := by
  have hpow : Real.rpow 2 (-1 : ℝ) ≤ Real.rpow 2 (-θ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (by linarith)
  have hhalf : Real.rpow 2 (-1 : ℝ) = (1 / 2 : ℝ) := by
    change (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ)
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) 1, Real.rpow_one]
    norm_num
  rw [← hhalf]
  exact hpow

private theorem packet8GaussianPartialShellCutoff_zero_below
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (p : ℝ × ℝ)
    (hp : Real.rpow 2 (-(j : ℝ)) * momentumNorm p ≤ 1) :
    packet8GaussianPartialShellCutoff D j θ p = 0 := by
  have hs := packet8PartialShellScale_pos j
  have hδ := packet8PartialShellOffset_le_one hθ
  have harg : Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm p ≤ 1 := by
    rw [packet8PartialShellScale_offset]
    calc
      Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (-θ) * momentumNorm p ≤
          Real.rpow 2 (-(j : ℝ)) * 1 * momentumNorm p := by
            have hmul := mul_le_mul_of_nonneg_left hδ hs.le
            exact mul_le_mul_of_nonneg_right (by simpa using hmul)
              (momentumNorm_nonneg p)
      _ = Real.rpow 2 (-(j : ℝ)) * momentumNorm p := by ring
      _ ≤ 1 := hp
  let P := packet7C3Parameters D
  change P.chi (Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm p) -
    P.chi (Real.rpow 2 (-(j : ℝ)) * momentumNorm p) = 0
  rw [P.chi.eq_one _ harg, P.chi.eq_one _ hp]
  ring

private theorem packet8GaussianPartialShellCutoff_zero_above
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ : θ ≤ 1) (p : ℝ × ℝ)
    (hp : 4 ≤ Real.rpow 2 (-(j : ℝ)) * momentumNorm p) :
    packet8GaussianPartialShellCutoff D j θ p = 0 := by
  have hδ := packet8PartialShellOffset_half_le_one hθ
  have harg : 2 ≤ Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm p := by
    rw [packet8PartialShellScale_offset]
    have hnonneg : 0 ≤ momentumNorm p := momentumNorm_nonneg p
    nlinarith [mul_le_mul_of_nonneg_left hδ hnonneg, hp]
  let P := packet7C3Parameters D
  change P.chi (Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm p) -
    P.chi (Real.rpow 2 (-(j : ℝ)) * momentumNorm p) = 0
  rw [P.chi.eq_zero _ harg, P.chi.eq_zero _ (le_trans (by norm_num) hp)]
  ring

/-- The partial-shell cutoff is supported in the common annulus
`1 < 2⁻ʲ |p| < 4`, uniformly for `0 ≤ θ ≤ 1`. -/
theorem packet8GaussianPartialShellCutoff_support
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (p : ℝ × ℝ)
    (hcut : packet8GaussianPartialShellCutoff D j θ p ≠ 0) :
    1 < Real.rpow 2 (-(j : ℝ)) * momentumNorm p ∧
      Real.rpow 2 (-(j : ℝ)) * momentumNorm p < 4 := by
  constructor
  · by_contra h
    exact hcut (packet8GaussianPartialShellCutoff_zero_below D j hθ₀ p (le_of_not_gt h))
  · by_contra h
    exact hcut (packet8GaussianPartialShellCutoff_zero_above D j hθ₁ p (le_of_not_gt h))

/-- The cutoff difference is nonnegative and at most one on the whole
plane. -/
theorem packet8GaussianPartialShellCutoff_nonneg_le_one
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (p : ℝ × ℝ) :
    0 ≤ packet8GaussianPartialShellCutoff D j θ p ∧
      packet8GaussianPartialShellCutoff D j θ p ≤ 1 := by
  let P := packet7C3Parameters D
  let r := momentumNorm p
  have hr : 0 ≤ r := momentumNorm_nonneg p
  have hs : 0 < Real.rpow 2 (-(j : ℝ)) := packet8PartialShellScale_pos j
  have hδ := packet8PartialShellOffset_le_one hθ₀
  have hargEq : Real.rpow 2 (-(j : ℝ) - θ) * r =
      Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (-θ) * r := by
    rw [packet8PartialShellScale_offset]
  have harg : Real.rpow 2 (-(j : ℝ) - θ) * r ≤
      Real.rpow 2 (-(j : ℝ)) * r := by
    rw [hargEq]
    calc
      Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (-θ) * r ≤
          Real.rpow 2 (-(j : ℝ)) * 1 * r := by
            have hmul := mul_le_mul_of_nonneg_left hδ hs.le
            exact mul_le_mul_of_nonneg_right (by simpa using hmul) hr
      _ = Real.rpow 2 (-(j : ℝ)) * r := by ring
  have hmono := P.chi.antitone harg
  change 0 ≤ P.chi (Real.rpow 2 (-(j : ℝ) - θ) * r) -
      P.chi (Real.rpow 2 (-(j : ℝ)) * r) ∧ _
  exact ⟨sub_nonneg.mpr hmono, by
    have hupper := P.chi.le_one (Real.rpow 2 (-(j : ℝ) - θ) * r)
    have hlower := P.chi.nonneg (Real.rpow 2 (-(j : ℝ)) * r)
    change P.chi (Real.rpow 2 (-(j : ℝ) - θ) * r) -
      P.chi (Real.rpow 2 (-(j : ℝ)) * r) ≤ 1
    linarith⟩

/-- Pointwise, the real-offset multiplier has the natural `2⁻ʲ` size.
This estimate alone does not give the R2 Fourier or Gram bounds. -/
theorem packet8GaussianPartialShellMultiplier_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ω : Bool) (p : ℝ × ℝ) :
    ‖packet8GaussianPartialShellMultiplier D j θ ω p‖ ≤
      Real.rpow 2 (-(j : ℝ)) := by
  have hcut := packet8GaussianPartialShellCutoff_nonneg_le_one D j hθ₀ p
  by_cases hz : packet8GaussianPartialShellCutoff D j θ p = 0
  · change ‖(packet8GaussianPartialShellCutoff D j θ p : ℂ) /
      referenceDensityShellDispersion ω p‖ ≤ _
    rw [hz, Complex.ofReal_zero, zero_div, norm_zero]
    exact (packet8PartialShellScale_pos j).le
  · have hsupp := packet8GaussianPartialShellCutoff_support D j hθ₀ hθ₁ p hz
    have hn : 0 < momentumNorm p := by
      have hs := packet8PartialShellScale_pos j
      nlinarith [hsupp.1]
    have hden : ‖referenceDensityShellDispersion ω p‖ = momentumNorm p :=
      referenceDensityShellDispersion_norm ω p
    rw [packet8GaussianPartialShellMultiplier, Complex.norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hcut.1, hden]
    calc
      packet8GaussianPartialShellCutoff D j θ p / momentumNorm p ≤
          1 / momentumNorm p := by
            exact div_le_div_of_nonneg_right hcut.2 (le_of_lt hn)
      _ ≤ Real.rpow 2 (-(j : ℝ)) := by
        rw [div_le_iff₀ hn]
        nlinarith [hsupp.1]

end TiltedIsing.Impl.RG.Weak51

end
