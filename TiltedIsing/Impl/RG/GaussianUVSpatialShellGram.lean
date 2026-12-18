-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVPartialShellMultiplier
public import TiltedIsing.Impl.RG.InfraredTorusGrid
public import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-!
# Discrete Gram bound for the real-offset Gaussian shell

Target (R2 Gram clause): for a shifted reciprocal grid of period size
`ςL ≥ 8`, the normalized squared Gram vectors of the real-offset shell
multiplier have size at most `C 2^j`, uniformly in `j`, `θ ∈ [0,1]`, and
chirality. This file proves the finite supported-grid form, parameterized by
the reciprocal chart and the finite annular support enclosure.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG
open MeasureTheory
open scoped InnerProductSpace

/-- The shifted-grid Gram estimate at shell scale `2^j`. `S` is any finite
enclosure of the multiplier's supported grid modes; the second premise says
that no omitted reciprocal mode contributes. -/
theorem packet8GaussianPartialShell_grid_gram_of_periodData
    (D : AdaptedInfraredCutoffData)
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (B V n v : ℝ)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hn : 8 ≤ n)
    (hv : 0 ≤ v) (hVn : v * n ^ 2 ≤ V)
    (hA : ∀ q, |(A.symm q).1| ≤ B * momentumNorm q ∧
      |(A.symm q).2| ≤ B * momentumNorm q)
    (shift : ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
        (chirality : Bool) (S : Finset (ℤ × ℤ)),
        (∀ z ∈ S, momentumNorm (infraredReciprocalPoint A n shift z) ≤
          4 * Real.rpow 2 (j : ℝ)) →
        (∀ z, z ∉ S →
          packet8GaussianPartialShellMultiplier D j θ chirality
            (infraredReciprocalPoint A n shift z) = 0) →
        ∃ U W : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S
          (infraredReciprocalPoint A n shift) v),
          (∀ x y, (v : ℂ) * (∑ z ∈ S,
            packet8GaussianPartialShellMultiplier D j θ chirality
              (infraredReciprocalPoint A n shift z) *
                Complex.exp (Complex.I * (momentumPairing
                  (infraredReciprocalPoint A n shift z) (x - y) : ℂ))) =
              ⟪U x, W y⟫_ℂ) ∧
          (∀ z, z ∉ S →
            packet8GaussianPartialShellMultiplier D j θ chirality
              (infraredReciprocalPoint A n shift z) = 0) ∧
          (∀ x, ‖U x‖ ^ 2 ≤ C * Real.rpow 2 (j : ℝ)) ∧
          (∀ y, ‖W y‖ ^ 2 ≤ C * Real.rpow 2 (j : ℝ)) := by
  let C : ℝ := V * (8 * B + (1 / 8 : ℝ)) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro j θ hθ₀ hθ₁ chirality S hS hSupport
  let s : ℝ := Real.rpow 2 (j : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := by
    dsimp [s]
    rw [Real.rpow_natCast]
    exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)))
  have hstop : 8 ≤ n * s := by nlinarith
  have hcard := infraredReciprocal_ball_card A B n (4 * s) hB
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) hn) (by positivity)
    hA shift (0, 0) S (by
      intro z hz
      have hz0 : infraredReciprocalPoint A n shift z - (0, 0) =
          infraredReciprocalPoint A n shift z := by
        ext <;> simp
      rw [hz0]
      exact hS z hz)
  have hcard' : (S.card : ℝ) ≤ (8 * B * n * s + 1) ^ 2 := by
    convert hcard using 1 <;> ring
  have hunit : 1 ≤ (1 / 8 : ℝ) * (n * s) := by
    exact (one_le_div (by norm_num : (0 : ℝ) < 8)).mpr hstop |>.trans_eq (by ring)
  have hbase : 8 * B * n * s + 1 ≤ (8 * B + (1 / 8 : ℝ)) * (n * s) := by
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hunit)]
  have hmass : v * S.card ≤ V * (8 * B + (1 / 8 : ℝ)) ^ 2 * s ^ 2 := by
    calc
      v * S.card ≤ v * ((8 * B + (1 / 8 : ℝ)) * (n * s)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hcard'.trans
          (pow_le_pow_left₀ (by positivity) hbase 2)) hv
      _ = (v * n ^ 2) * (8 * B + (1 / 8 : ℝ)) ^ 2 * s ^ 2 := by ring
      _ ≤ V * (8 * B + (1 / 8 : ℝ)) ^ 2 * s ^ 2 := by gcongr
  have hpowInv : Real.rpow 2 (-(j : ℝ)) = s⁻¹ := by
    dsimp [s]
    change (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ (j : ℝ))⁻¹
    exact Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) (j : ℝ)
  have hmult (z : ℤ × ℤ) (hz : z ∈ S) :
      ‖packet8GaussianPartialShellMultiplier D j θ chirality
        (infraredReciprocalPoint A n shift z)‖ ≤ s⁻¹ := by
    calc
      _ ≤ Real.rpow 2 (-(j : ℝ)) := packet8GaussianPartialShellMultiplier_norm_le
        D j hθ₀ hθ₁ chirality (infraredReciprocalPoint A n shift z)
      _ = s⁻¹ := hpowInv
  obtain ⟨U, W, hinner, hU, hW⟩ := infraredDiscreteGram_bound S
    (infraredReciprocalPoint A n shift) v (s⁻¹) hv
    (packet8GaussianPartialShellMultiplier D j θ chirality) hmult
  have hbudget : v * S.card * s⁻¹ ≤ C * s := by
    calc
      _ ≤ (V * (8 * B + (1 / 8 : ℝ)) ^ 2 * s ^ 2) * s⁻¹ :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = C * s := by dsimp [C]; field_simp
  refine ⟨U, W, hinner, hSupport, ?_, ?_⟩
  · intro x
    exact (hU x).trans (by simpa [s] using hbudget)
  · intro y
    exact (hW y).trans (by simpa [s] using hbudget)

end TiltedIsing.Impl.RG.Weak51

end
