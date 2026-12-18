-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondComparison
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointComparison
import Mathlib.Tactic

/-! # The outgoing comparison from the signed identification

The native point-word estimate and the Taylor scalar bound are
inserted with their actual divisors. The premises name the remaining
identification of the printed jets and the chart's raw quartic estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The fixed-depth outgoing comparison follows from the signed
native point identification and the chart's raw quartic measured
relative to the propagated endpoint. The Taylor output and the
native output each retain their own square divisor. -/
theorem chartCalibratedSecond_comparison_of_pointJets_and_chartQuartic (D : AdaptedInfraredCutoffData) :
    ∃ r A Q : ℝ, 0 < r ∧ 0 ≤ A ∧ 0 ≤ Q ∧
      ∀ (a : ℝ) (h : Hist 1) (B : JetKernel chartCellFermi) (w : ℕ → ℝ)
        (ell z η J : ℝ), 0 ≤ η → η ≤ r → 0 ≤ J →
        |bareCoordinate a| / 4 ≤ η → (∀ k ≤ 1, |w k / 4| ≤ η) →
        w 2 = ell / (1 + z)^2 → (h (Fin.last 1)).1.2.2 = (w 1 : ℂ) / 2 →
        let U := planeBare a + planeFastContribution 0 (planeBare a)
        let V := secondPointFast (planePrepared U) (planeRatio U) 0
        let C := chartTwoStartUnitCandidate D.shell
        let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D (fun k => w k / 4))).z 2
        ((z : ℂ) = planeRatio V ∧ (ell : ℂ) = (w 1 : ℂ) + planeEll V) →
        ‖L / 2 - (w 1 : ℂ) / 4‖ ≤ J * η ^ 2 →
        ‖(ρ : ℂ) - (z : ℂ)‖ ≤ (Real.sqrt 2 * A) * η * (2 : ℝ)^(-(1 / 2 : ℝ)) ∧
        ‖quarticIncrement L (ρ : ℂ) (h (Fin.last 1)).1.2.2 / 2 -
            ((w 2 : ℂ) - (w 1 : ℂ)) / 4‖ ≤
          (Real.sqrt 2 * (4 * (J + Q) + 16 * (1 + Q) * A)) * η ^ 2 * (2 : ℝ)^(-(1 / 2 : ℝ)) := by
  obtain ⟨r, A, Q, hr, hA, hQ, H⟩ := secondTaylor_sub_pointRatio_bound D
  refine ⟨min 1 r, A, Q, lt_min one_pos hr, hA, hQ, ?_⟩
  intro a h B w ell z η J hη hηr hJ ha hSmall hw hu U V C L ρ hJets hL
  obtain ⟨hρ, hz, hRate, hErr⟩ := H a (fun k => w k / 4) η hη
    (hηr.trans (min_le_right _ _)) ha hSmall
  have hη₁ : η ≤ 1 := hηr.trans (min_le_left _ _)
  have hηsquare : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη₁)]
  have hrad : Real.sqrt 2 * (2 : ℝ)^(-(1 / 2 : ℝ)) = 1 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow,
      mul_inv_cancel₀ (by positivity)]
  have hr' : ‖(ρ : ℂ) - (z : ℂ)‖ ≤ A * η := by
    rw [hJets.1]
    refine hRate.trans_eq ?_
    linear_combination (A * η) * hrad
  have hcarry : ‖(w 1 : ℂ) / 4‖ ≤ η := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show ‖(4 : ℂ)‖ = 4 by norm_num]
    simpa only [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using hSmall 1 le_rfl
  have hMass : ‖(ell : ℂ) / 4‖ ≤ (1 + Q) * η := by
    rw [hJets.2, add_div]
    calc
      _ ≤ η + Q * η := (norm_add_le _ _).trans (add_le_add hcarry
        (hErr.trans (mul_le_mul_of_nonneg_left hηsquare hQ)))
      _ = _ := by ring
  have hQdiff : ‖L / 2 - (ell : ℂ) / 4‖ ≤ (J + Q) * η ^ 2 := by
    rw [hJets.2, add_div, sub_add_eq_sub_sub]
    exact ((norm_sub_le _ _).trans (add_le_add hL hErr)).trans_eq (by ring)
  exact chartCalibratedSecond_comparison_of_raw_bounds D.shell h B w ell z ρ hη (by positivity)
    hw hu hρ (hJets.1.symm ▸ hz) hr' hMass hQdiff

end TiltedIsing.Impl.Reference.GMT17Printed
