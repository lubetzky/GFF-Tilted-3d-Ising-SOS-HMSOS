-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOrdinaryDegreeBudget
import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-! # Independent absolute costs for the ordinary interaction and compensator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private noncomputable def vacuumPlanarAbsAdd (a b : ℂ) : ℂ :=
  if a = 0 then b else ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) * a

private theorem vacuumPlanarAbsAdd_norm (a b : ℂ) :
    ‖vacuumPlanarAbsAdd a b‖ = ‖a‖ + ‖b‖ := by
  unfold vacuumPlanarAbsAdd
  by_cases h : a = 0
  · simp [h]
  · rw [ite_eq_right h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      add_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private theorem vacuumPlanarAbsAdd_mul (a b c : ℂ) (hc : ‖c‖ = 1) :
    vacuumPlanarAbsAdd (a*c) (b*c) = vacuumPlanarAbsAdd a b * c := by
  have hc' : c ≠ 0 := by
    intro h
    simp [h] at hc
  unfold vacuumPlanarAbsAdd
  simp only [mul_eq_zero, hc', or_false, norm_mul, hc, mul_one]
  split_ifs <;> simp only [mul_assoc]

/-- Add the two absolute costs before any cancellation in the
compensated input. A common phase has unit norm and preserves each
exterior and translation law. -/
noncomputable def vacuumPlanarCompensatedEnvelope {p : Fin 2 → ℝ × ℝ}
    (U J : JetKernel p) : JetKernel p where
  value n a x := vacuumPlanarAbsAdd (U.value n a x) (J.value n a x)
  antisymmetric n a x σ := by
    rw [U.antisymmetric, J.antisymmetric]
    simp only [mul_comm (Equiv.Perm.sign σ : ℂ) _]
    apply vacuumPlanarAbsAdd_mul
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  support n a h x := by
    rw [U.support n a h x, J.support n a h x]
    simp [vacuumPlanarAbsAdd]
  translate n a x t := by
    rw [U.translate, J.translate]
    exact vacuumPlanarAbsAdd_mul _ _ _ (renormalizedLatticeCharacter_norm _ _)

/-- The absolute cutoff-correction child pays the complete ordinary and
compensator coefficients separately, including a site where they cancel. -/
theorem vacuumPlanarCompensatedEnvelope_norm {p : Fin 2 → ℝ × ℝ}
    (U J : JetKernel p) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖(vacuumPlanarCompensatedEnvelope U J).value n a x‖ = ‖U.value n a x‖ + ‖J.value n a x‖ :=
  vacuumPlanarAbsAdd_norm _ _

/-- At a positive scale the engineering mass is the sum of the two
individual masses. Both use the same jet and degree weights. -/
theorem vacuumPlanarCompensatedEnvelope_normAt {p : Fin 2 → ℝ × ℝ}
    (U J : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (vacuumPlanarCompensatedEnvelope U J).normAt κ ρ s = U.normAt κ ρ s + J.normAt κ ρ s := by
  have hSector (n : ℕ) (a : Fin (n+1) → JetLeg) :
      (vacuumPlanarCompensatedEnvelope U J).sectorNorm κ s n a =
        U.sectorNorm κ s n a + J.sectorNorm κ s n a := by
    rw [JetKernel.sectorNorm_eq_at _ κ s n a 0, JetKernel.sectorNorm_eq_at _ κ s n a 0,
      JetKernel.sectorNorm_eq_at _ κ s n a 0, ← ENNReal.tsum_add]
    apply tsum_congr
    intro z
    have hw : 0 ≤ s ^ jetWordOrder a * jetPositionWeight κ s z.val :=
      mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _)
    rw [vacuumPlanarCompensatedEnvelope_norm, add_mul,
      ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) hw) (mul_nonneg (norm_nonneg _) hw)]
  simp only [JetKernel.normAt, JetKernel.degreeNorm, hSector, ENNReal.tsum_add, mul_add]

end TiltedIsing.Impl.RG.Packet3

