-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import Mathlib.Tactic

/-! # Paying the marked input divisor with the degree reserve -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Scalar multiplication of a signed row multiplies its mass by the scalar norm. -/
theorem nativeJetMass_smul_eq
    {f m : ℕ} (T κ ρ s r : ℝ) [Fact (0 < r*T)]
    (dirs : Fin f → List (Fin 2)) (a : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ s r dirs (a • U) = ‖a‖ₑ * nativeJetMass T κ ρ s r dirs U := by
  unfold nativeJetMass
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  simp only [enorm_eq_nnnorm]
  ac_rfl

private theorem nativeJetMass_degree_reserve_mul
    {f m : ℕ} (T κ ρ s r b : ℝ) [Fact (0 < r*T)] (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hb : 0 < b)
    (dirs : Fin f → List (Fin 2)) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    ENNReal.ofReal (b^f) * nativeJetMass T κ (ρ/b) s r dirs U =
      nativeJetMass T κ ρ s r dirs U := by
  unfold nativeJetMass
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_pow]
  congr 2
  field_simp

/-- Transforming the marked input by its actual field divisor costs no
mass in an auxiliary degree weight `ρ / √b`, when `‖ζ‖ ≤ b`. The same
estimate applies to the signed difference before taking variation. -/
theorem nativeSquareSource_inputDegreeReserve
    {f m : ℕ} (T κ ρ s r b : ℝ) [Fact (0 < r*T)]
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hb : 1 ≤ b) (ζ : ℂ) (hζ : ‖ζ‖ ≤ b)
    (dirs : Fin f → List (Fin 2)) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ (ρ/Real.sqrt b) s r dirs (ζ^(f/2) • U) ≤
      nativeJetMass T κ ρ s r dirs U := by
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hb₁ : 1 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb₀).mpr (by simpa using hb)
  have hPow : ‖ζ^(f/2)‖ ≤ Real.sqrt b ^ f := by
    rw [norm_pow]
    calc
      _ ≤ b^(f/2) := pow_le_pow_left₀ (norm_nonneg _) hζ _
      _ = Real.sqrt b^(2*(f/2)) := by rw [pow_mul, Real.sq_sqrt hb₀]
      _ ≤ _ := pow_le_pow_right₀ hb₁ (by omega)
  rw [nativeJetMass_smul_eq, ← nativeJetMass_degree_reserve_mul T κ ρ s r _
    hs hρ (zero_lt_one.trans_le hb₁) dirs U, ← ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hPow) le_rfl

/-- Undo the auxiliary outgoing normalization and return to the original
degree weight. The factor `√b` covers odd index degrees as well, so no
positivity or parity proof about zero rows is required to use the bound. -/
theorem nativeSquareSource_outputDegreeReserve
    {f m : ℕ} (T κ ρ s r b : ℝ) [Fact (0 < r*T)]
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hb : 1 ≤ b)
    (dirs : Fin f → List (Fin 2)) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ s r dirs (((b : ℂ)⁻¹)^(f/2) • U) ≤
      ENNReal.ofReal (Real.sqrt b) * nativeJetMass T κ (ρ/Real.sqrt b) s r dirs U := by
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hb₁ : 1 ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hb₀).mpr (by simpa using hb)
  have hpos := zero_lt_one.trans_le hb₁
  have hPow : ‖((b : ℂ)⁻¹)^(f/2)‖ * Real.sqrt b ^ f ≤ Real.sqrt b := by
    have hInv : ‖((b : ℂ)⁻¹)^(f/2)‖ = (Real.sqrt b ^ (2*(f/2)))⁻¹ := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb₀,
        pow_mul, Real.sq_sqrt hb₀, inv_pow]
    rw [hInv, ← div_eq_inv_mul]
    calc
      _ ≤ Real.sqrt b^(2*(f/2)+1) / Real.sqrt b^(2*(f/2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ hb₁ (show f ≤ 2*(f/2)+1 by omega)
      _ = _ := by rw [pow_succ]; field_simp
  rw [nativeJetMass_smul_eq, ← nativeJetMass_degree_reserve_mul T κ ρ s r _
    hs hρ hpos dirs U, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hPow) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
