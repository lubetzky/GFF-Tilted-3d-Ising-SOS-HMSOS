-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Compatible degree reserves for the position shells -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- One stored degree weight suffices for both sectors. The auxiliary
weight `(24/25) ρ` pays the marked input division and also leaves room
for the connected reserve. The ordinary unary estimate can use the
full incoming degree weight. -/
theorem nativePositionShell_degree_reserves_of_inverse_divisor_guard
    (ρ Γ : ℝ) (hΓ : 1 ≤ Γ) (hρ : 20 * Real.sqrt Γ ≤ ρ)
    (d ζinv : ℂ) (hd : ‖d‖ ≤ 17/16) (hζ : ‖ζinv‖ ≤ 17/16) :
    let A := (24/25 : ℝ) * ρ
    0 < A ∧
    ρ * Real.sqrt (‖ζinv‖/2) + 4 * Real.sqrt Γ ≤ A ∧
    (ρ * Real.sqrt (‖ζinv‖/2) + ρ/4 ≤ ρ ∧ Γ ≤ (ρ/4)^2) ∧
    (ρ * Real.sqrt (1/2) + A/4 ≤ A ∧ Γ ≤ (A/4)^2) ∧
    A * Real.sqrt ‖d‖ ≤ ρ := by
  intro A
  have hΓ' : 0 < Γ := zero_lt_one.trans_le hΓ
  have hs : 0 < Real.sqrt Γ := Real.sqrt_pos.2 hΓ'
  have hρ' : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20) hs).trans_le hρ
  have hA : 0 < A := by dsimp [A]; positivity
  have hOrd : Real.sqrt (‖ζinv‖/2) ≤ 3/4 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hMark : Real.sqrt (1/2 : ℝ) ≤ 18/25 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hDiv : Real.sqrt ‖d‖ ≤ 25/24 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hTree : 4 * Real.sqrt Γ ≤ ρ/5 := by linarith
  have hGram (x : ℝ) (hx : Real.sqrt Γ ≤ x) : Γ ≤ x^2 := by
    rw [← Real.sq_sqrt hΓ'.le]
    exact pow_le_pow_left₀ hs.le hx _
  refine ⟨hA, ?_, ⟨?_, hGram _ (by linarith)⟩, ⟨?_, hGram _ (by dsimp [A]; linarith)⟩, ?_⟩
  · dsimp [A]
    linarith [mul_le_mul_of_nonneg_left hOrd hρ'.le]
  · linarith [mul_le_mul_of_nonneg_left hOrd hρ'.le]
  · dsimp [A]
    linarith [mul_le_mul_of_nonneg_left hMark hρ'.le]
  · refine (mul_le_mul_of_nonneg_left hDiv hA.le).trans_eq ?_
    dsimp [A]
    ring

/-- A marked field conversion can be charged in an auxiliary degree
weight without changing the stored weight or its spatial integral. -/
theorem nativePosition_scaledInputMass_le_of_degreeReserve
    {X : Type*} [MeasurableSpace X] (f : ℕ) (hf : Even f) (A ρ : ℝ) (hA : 0 ≤ A)
    (d : ℂ) (h : A * Real.sqrt ‖d‖ ≤ ρ) (w : X → ℝ≥0∞) (μ : VectorMeasure X ℂ) :
    ENNReal.ofReal (A^f) * (∫⁻ x, w x ∂((d^(f/2)) • μ).variation) ≤
      ENNReal.ofReal (ρ^f) * ∫⁻ x, w x ∂μ.variation := by
  have hNorm : ‖d‖^(f/2) = (Real.sqrt ‖d‖)^f := by
    obtain ⟨k, hk⟩ := hf
    have hf' : f = 2*k := by omega
    rw [hf', pow_mul, Real.sq_sqrt (norm_nonneg _)]
    congr 1
    omega
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hA _),
    hNorm, ← mul_pow]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h _)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
