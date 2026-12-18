-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportWeight

/-! # Engineering weights for the positive-degree ultraviolet error -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

/-- On the unit representative scale, the degree penalty in the ultraviolet
comparison is bounded by `s⁻²`. The remaining exponential weight is
exactly the diameter weight of the signed cumulant error
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletEngineeringError_le_diameterMass
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (x : Fin (2 * d) → (ℤ × ℤ) ⧸ Γ)
    (err : Finset (Fin (2 * d)) → ℂ) (q κ ρ s : ℝ)
    (hq : 0 ≤ q) (hρ : 0 < ρ) (hs : 0 < s) (hscale : 2 * ρ * Real.sqrt s ≤ 1) :
    (∑' k : ℕ, ENNReal.ofReal (q *
      ∑ U : Finset (Fin (2 * d)),
        if h : U.card = k + 2 then
          (2 : ℝ) ^ (k + 2) *
            ((ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2)) *
              Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ
                (x ∘ U.orderEmbOfFin h)))) * ‖err U‖
        else 0)) ≤
      ENNReal.ofReal (q * (s ^ 2)⁻¹) *
        ENNReal.ofReal (∑ U, (if 2 ≤ U.card then
          Real.exp ((κ * Real.sqrt s) * Real.sqrt (lastModeOutputDiameter Γ x U))
          else 0) * ‖err U‖) := by
  rw [lastMode_ultravioletEngineeringMass_eq Γ x _ (fun _ => norm_nonneg _) q κ ρ s hq hρ hs,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U _
  by_cases hU : 2 ≤ U.card
  · simp only [ite_eq_left hU]
    rw [Real.sqrt_mul hs.le, ← mul_assoc κ]
    have hdeg := lastMode_ultravioletDegreeWeight_le s ρ 1 hs hρ.le one_pos hscale U.card
    simp only [abs_one, inv_one, one_pow, mul_one] at hdeg
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hdeg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg (err U)))
  · simp only [ite_eq_right hU, zero_mul, mul_zero, le_refl]

end TiltedIsing.Impl.Transfer
