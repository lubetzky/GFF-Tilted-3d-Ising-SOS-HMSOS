-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalKernels
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import TiltedIsing.Impl.RG.SmoothSourceCumulants

/-! # Mixed local source momenta on the physical half chart -/

public section

namespace TiltedIsing.Impl.RG

open Weak51

/-- A mixed local bilinear on the physical half chart cannot conserve
momentum with a small source transfer, including zero transfer. The same
band serves every shell since the two adapted field radii only decrease.
This is the momentum exclusion used at manuscript §5.7.3 [`sec:height-gaussianity`]. -/
theorem routeB_mixedLocalMomentum_ne_reciprocal_on_halfChart
    (A : AdaptedInfraredCutoffData) (j : ℕ) {v u : Fin 2} (hvu : v ≠ u)
    (qB qW p : ℝ × ℝ) :
    let D := movingNativeChart A
    let Δ := momentumTorusDistance (A.shell.p 0) (A.shell.p 1)
    momentumNorm (D.A qB) ≤ 2 * infraredScale D.shell j →
    momentumNorm (D.A qW) ≤ 2 * infraredScale D.shell j →
    ‖p‖ ≤ Δ / 8 →
    ¬ InfraredReciprocalMomentum
      ((D.shell.p v - D.shell.p u) + (qB - qW) + p) := by
  intro D Δ hB hW hp
  have hD : 2 * infraredScale D.shell j ≤ A.shell.dStar.val := by
    change 2 * ((A.shell.dStar.val / 2) / (2 : ℝ)^j) ≤ A.shell.dStar.val
    calc
      _ = A.shell.dStar.val / (2 : ℝ)^j := by ring
      _ ≤ _ := div_le_self A.shell.dStar.property.le (one_le_pow₀ (by norm_num))
  have hSize (q : ℝ × ℝ) (hq : momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j) :
      ‖q‖ < Δ / 16 := by
    calc
      ‖q‖ = ‖A.A.symm (A.A q)‖ := by rw [A.A.symm_apply_apply]
      _ ≤ ‖A.A.symm.toContinuousLinearMap‖ * ‖A.A q‖ :=
        A.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖A.A.symm.toContinuousLinearMap‖ * A.shell.dStar.val :=
        mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans (hq.trans hD))
          (norm_nonneg _)
      _ < Δ / 16 := by
        have h := A.adapted_separation_margin
        change 2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ < Δ / 8 at h
        nlinarith only [h]
  have hGap : 0 < Δ / 2 := by
    linarith only [hSize qB hB, norm_nonneg qB]
  have hDist : momentumTorusDistance (A.shell.p v) (A.shell.p u) = Δ := by
    fin_cases v <;> fin_cases u
    · exact (hvu rfl).elim
    · rfl
    · exact momentumTorusDistance_comm _ _
    · exact (hvu rfl).elim
  apply smoothSource_massMomentum_ne_reciprocal
    {k | InfraredReciprocalMomentum k} (D.shell.p v - D.shell.p u) (qB - qW) p hGap
  · rintro k ⟨m, n, rfl⟩
    let z : ℝ × ℝ := (D.shell.p v - D.shell.p u) -
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
    have hInf : Δ ≤ momentumNorm z := by
      rw [← hDist]
      apply csInf_le
      · exact ⟨0, by rintro _ ⟨a, b, rfl⟩; exact momentumNorm_nonneg _⟩
      · exact ⟨m, n, rfl⟩
    have hNorm := momentumNorm_le_sqrt_two_mul_productNorm z
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    linarith only [hInf.trans (hNorm.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg z)))]
  · linarith only [norm_sub_le qB qW, hSize qB hB, hSize qW hW]
  · linarith only [hp]

end TiltedIsing.Impl.RG
