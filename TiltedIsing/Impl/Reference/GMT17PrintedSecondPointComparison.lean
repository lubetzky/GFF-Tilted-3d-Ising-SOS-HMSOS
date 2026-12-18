-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTaylorOutgoing
import Mathlib.Tactic

/-! # The second outgoing Taylor ratio and the native point readouts -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- On a common prescribed quartic prefix, the independently
computed Taylor ratio and the full native point ratio are within the
fixed-depth comparison rate. The two divisors are guarded separately.
The constant quartic estimate is for the fast correction. -/
theorem secondTaylor_sub_pointRatio_bound (D : AdaptedInfraredCutoffData) :
    ∃ r A Q : ℝ, 0 < r ∧ 0 ≤ A ∧ 0 ≤ Q ∧
      ∀ (a : ℝ) (l : CriticalQuarticHistory) (η : ℝ), 0 ≤ η → η ≤ r →
        |bareCoordinate a| / 4 ≤ η → (∀ k ≤ 1, |l k| ≤ η) →
        let U := planeBare a + planeFastContribution 0 (planeBare a)
        let V := secondPointFast (planePrepared U) (planeRatio U) 0
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D l)).z 2
        ‖(ρ : ℂ)‖ ≤ 1 / 2 ∧ ‖planeRatio V‖ ≤ 1 / 2 ∧
        ‖(ρ : ℂ) - planeRatio V‖ ≤ (Real.sqrt 2 * A) * η * (2 : ℝ)^(-(1 / 2 : ℝ)) ∧
        ‖planeEll V / 4‖ ≤ Q * η ^ 2 := by
  obtain ⟨r₁, T, hr₁, hT, HT⟩ := canonicalTaylorRatio_quadratic_prefix D
  obtain ⟨r₂, C, C₆, G, hr₂, hC, hC₆, hG, H⟩ := secondPreparedPoint_full_readouts_le
  let A := T + 32 * C
  let Q := 4 * (4 * C₆ + 32 * G * C ^ 2)
  let r := min r₁ (min (r₂ / 4) (min 1 (1 / (2 * (1 + A)))))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hAr : 0 < 2 * (1 + A) := by positivity
  refine ⟨r, A, Q, lt_min hr₁ (lt_min (div_pos hr₂ (by norm_num))
    (lt_min one_pos (div_pos one_pos hAr))), hA, hQ, ?_⟩
  intro a l η hη hηr hv hl U V ρ
  have hη₁ : η ≤ 1 :=
    (hηr.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηr₂ : η ≤ r₂ / 4 :=
    (hηr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hv₂ : |bareCoordinate a| ≤ r₂ := by linarith
  have hvη : |bareCoordinate a| ≤ 4 * η := by linarith
  have hηsquare : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη₁)]
  have hGuard : A * η ≤ 1 / 2 := by
    have hh := (le_div_iff₀ hAr).mp ((hηr.trans (min_le_right _ _)).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh, hη]
  have hrho : ‖(ρ : ℂ)‖ ≤ T * η ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact HT 1 l η hη (hηr.trans (min_le_left _ _)) hl 2 (by norm_num)
  obtain ⟨hR, hE⟩ := H a hv₂
  have hrho' : ‖(ρ : ℂ)‖ ≤ T * η := hrho.trans (mul_le_mul_of_nonneg_left hηsquare hT)
  have hR' : ‖planeRatio V‖ ≤ (32 * C) * η := by
    refine (hR.trans (mul_le_mul_of_nonneg_left hvη (by positivity))).trans_eq ?_
    ring
  have htwo : Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow,
      mul_inv_cancel₀ (by positivity)]
  refine ⟨hrho'.trans ((mul_le_mul_of_nonneg_right ?_ hη).trans hGuard),
    hR'.trans ((mul_le_mul_of_nonneg_right ?_ hη).trans hGuard), ?_, ?_⟩
  · dsimp only [A]
    linarith
  · dsimp only [A]
    linarith
  · calc
      _ ≤ T * η + (32 * C) * η := (norm_sub_le _ _).trans (add_le_add hrho' hR')
      _ = A * η := by dsimp only [A]; ring
      _ = _ := by linear_combination -(A * η) * htwo
  · rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    refine (div_le_div_of_nonneg_right hE (by norm_num)).trans ?_
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hvη 2) (by positivity : 0 ≤ 4 * C₆ + 32 * G * C ^ 2)
    dsimp only [Q]
    linarith only [h]

end TiltedIsing.Impl.Reference.GMT17Printed
