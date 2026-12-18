-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.Reference.PositionPlaneIrrelevantCarry
import Mathlib.Tactic

/-! # Pretrim moments in the outgoing engineering units -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Halving the engineering scale and degree weight keeps the pretrim
mass finite, also after outgoing field normalization. The spatial
weight stays at the incoming radius. -/
theorem nativeJetPlaneFamilyMass_half_normalize_le {I : Type*}
    (f : I → ℕ) (κ ρ r : ℝ) (hρ : 0 ≤ ρ) (hr : 0 < r)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ℂ) (hζ : ‖ζ⁻¹‖ ≤ 2) :
    nativeJetPlaneFamilyMass (m := 0) f κ (ρ/2) (r/2) r dirs
      (fun l => (ζ⁻¹ ^ (f l / 2)) • U l) ≤ 4 * nativeJetPlaneFamilyMass f κ ρ r r dirs U := by
  unfold nativeJetPlaneFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let n := f l
  let k := ordinaryJetOrder (dirs l)
  have hInv : ‖ζ⁻¹‖ ^ (n / 2) ≤ (2 : ℝ)^n := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hCoeff : (ρ/2)^n * (Real.sqrt (r/2))^n * (r/2)^k / (r/2)^2 * ‖ζ⁻¹‖^(n/2) ≤
      4 * (ρ^n * (Real.sqrt r)^n * r^k / r^2) := by
    calc
      _ ≤ (ρ/2)^n * (Real.sqrt r)^n * r^k / (r/2)^2 * 2^n := by
        gcongr <;> linarith
      _ = _ := by
        rw [div_pow]
        field_simp
        <;> ring
  change ENNReal.ofReal ((ρ/2)^n * (Real.sqrt (r/2))^n * (r/2)^k / (r/2)^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂((ζ⁻¹ ^ (n/2)) • U l).variation) ≤
    4 * (ENNReal.ofReal (ρ^n * (Real.sqrt r)^n * r^k / r^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation)
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← mul_assoc, ← mul_assoc, ← ofReal_norm, norm_pow,
    ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
