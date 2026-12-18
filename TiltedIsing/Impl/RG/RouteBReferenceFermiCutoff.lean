-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBareDiagonal
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
import Mathlib.Tactic

/-! # Fermi points lie outside the native half-scale field filter -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The outer chart's separation margin puts both Fermi points outside
the field sampler installed at the native half-scale. -/
theorem routeB_nativeHalfScale_cutoff_at_fermi_eq_zero
    (A : AdaptedInfraredCutoffData) (i : Fin 2) :
    let G := physicalNativeShellChart (movingNativeChart A)
    jetCircularSamplingCutoff (jetEnlargedSamplingRadius G 0) (G.shell.p i) = 0 := by
  intro G
  let δ := momentumTorusDistance (A.shell.p 0) (A.shell.p 1)
  have hδ : δ ≤ 4 * ‖A.shell.p i‖ := by
    have hsame : ‖A.shell.p 0‖ = ‖A.shell.p 1‖ := by rw [A.opposite_zeros, norm_neg]
    have hsum : ‖A.shell.p 0‖ + ‖A.shell.p 1‖ = 2 * ‖A.shell.p i‖ := by
      fin_cases i
      · change _ = 2 * ‖A.shell.p 0‖
        linarith only [hsame]
      · change _ = 2 * ‖A.shell.p 1‖
        linarith only [hsame]
    calc
      δ ≤ momentumNorm (A.shell.p 0 - A.shell.p 1) := by
        apply csInf_le
        · exact ⟨0, by rintro r ⟨m, n, rfl⟩; exact momentumNorm_nonneg _⟩
        · refine ⟨0, 0, ?_⟩
          congr 1
          ext <;> simp
      _ ≤ Real.sqrt 2 * ‖A.shell.p 0 - A.shell.p 1‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * (‖A.shell.p 0‖ + ‖A.shell.p 1‖) := by
        apply mul_le_mul
        · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        · exact norm_sub_le _ _
        · exact norm_nonneg _
        · norm_num
      _ = 4 * ‖A.shell.p i‖ := by rw [hsum]; ring
  have hd : infraredScale G.shell 0 = A.shell.dStar.val / 2 := by
    change (A.shell.dStar.val / 2) / (2 : ℝ) ^ (0 : ℕ) = _
    simp
  have hp : ‖G.shell.p i‖ = ‖A.shell.p i‖ := rfl
  have hA : ‖G.A.symm.toContinuousLinearMap‖ = ‖A.A.symm.toContinuousLinearMap‖ := rfl
  have houter : 2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ < δ / 8 :=
    A.adapted_separation_margin
  have hsmall : 2 * jetEnlargedSamplingRadius G 0 < ‖G.shell.p i‖ := by
    unfold jetEnlargedSamplingRadius
    rw [hd, hp]
    rcases le_total ‖jetAdaptedMomentumInverse G‖ 1 with h | h
    · rw [max_eq_left h]
      linarith [A.shell.zero_separation]
    · rw [max_eq_right h]
      have hi := jetAdaptedMomentumInverse_norm_le G
      rw [hA] at hi
      have hmul := mul_le_mul_of_nonneg_right hi A.shell.dStar.property.le
      nlinarith only [hmul, houter, hδ]
  by_contra hn
  have hs := infraredExternalCutoffProfile_support
    (show (jetEnlargedSamplingRadius G 0)⁻¹ • G.shell.p i ∈ Function.support
      (fun q => (infraredExternalCutoffProfile q : ℂ)) from hn)
  have hr := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0).1
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)] at hs
  exact hsmall.not_ge (by simpa [mul_comm] using (inv_mul_le_iff₀ hr).mp hs)

end TiltedIsing.Impl.RG.Packet3
