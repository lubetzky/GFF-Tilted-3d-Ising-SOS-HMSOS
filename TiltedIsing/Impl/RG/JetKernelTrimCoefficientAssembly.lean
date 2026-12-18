-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimNormAssembly
public import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
import Mathlib.Tactic

/-!
# Restoring the degree factorials after Taylor coefficient estimates
 The two nonzero remainder degrees are assembled
into the complete norm. These conditional helpers isolate exactly
the two raw coefficient inequalities; they are not source nodes.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The two raw coefficient bounds control all ordered relative
remainder degrees, including their exact input factorials. -/
theorem JetKernel.trimRelativeMass_le_of_coefficientMass_bounds
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (κ s : ℝ) (C : ENNReal)
    (hq : (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
        ‖K.quadraticTrimCoefficient D k a y‖ₑ *
          ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) ![0, y])) ≤
        C * ((Nat.factorial 2 : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s 0))
    (h4 : (∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3,
        ‖K.quarticTrimCoefficient D k a x.val‖ₑ *
          ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) x.val)) ≤
        C * ((Nat.factorial 4 : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s 2))
    (n : ℕ) :
    jetRelativeMass (K.trimRelativeCoefficients D k) κ (s / 2) (n + 1) ≤
      C * ((Nat.factorial (n + 2) : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s n) := by
  rcases n with _ | _ | _ | n
  · apply le_trans _ hq
    rw [jetRelativeMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq
      (fun x : RGAnchoredPositionTuple 1 =>
        ‖K.trimRelativeCoefficients D k 1 a x‖ₑ *
          ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) x.val))]
    apply ENNReal.tsum_le_tsum
    intro y
    change ‖(if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
        K.quadraticTrimCoefficient D k a y else 0)‖ₑ *
        ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) ![0, y]) ≤
      ‖K.quadraticTrimCoefficient D k a y‖ₑ *
        ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) ![0, y])
    split_ifs <;> simp
  · simp only [jetRelativeMass, JetKernel.trimRelativeCoefficients, enorm_zero,
      zero_mul, tsum_zero, zero_le]
  · apply le_trans _ h4
    rw [jetRelativeMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    apply ENNReal.tsum_le_tsum
    intro x
    change ‖(if jetIrrelevantWord a ∧ jetWordOrder a = 1 then
        K.quarticTrimCoefficient D k a x.val else 0)‖ₑ * _ ≤ _
    split_ifs <;> simp
  · simp only [jetRelativeMass, JetKernel.trimRelativeCoefficients, enorm_zero,
      zero_mul, tsum_zero, zero_le]

/-- The complete trimming norm follows from the two raw coefficient
mass bounds. The retained mass pays one; the common constant applies
only once to their disjoint sum. -/
theorem JetKernel.trim_normAt_half_le_of_coefficientMass_bounds
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (C : ENNReal) (hC : 1 ≤ C)
    (hq : (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
        ‖K.quadraticTrimCoefficient D k a y‖ₑ *
          ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) ![0, y])) ≤
        C * ((Nat.factorial 2 : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s 0))
    (h4 : (∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3,
        ‖K.quarticTrimCoefficient D k a x.val‖ₑ *
          ENNReal.ofReal ((s / 2) ^ jetWordOrder a * jetPositionWeight κ (s / 2) x.val)) ≤
        C * ((Nat.factorial 4 : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s 2)) :
    (K.trim D k).normAt κ ρ (s / 2) ≤ C * K.pretrimNorm κ ρ s := by
  apply K.trim_normAt_le_of_remainder_mass_le D k κ ρ s hκ hs C hC
  rw [JetKernel.pretrimNorm, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    _ ≤ ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        (((n + 2).factorial : ENNReal)⁻¹ *
          (C * ((Nat.factorial (n + 2) : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s n))) :=
      mul_le_mul_right (mul_le_mul_right
        (K.trimRelativeMass_le_of_coefficientMass_bounds D k κ s C hq h4 n) _) _
    _ = _ := by
      have hf : ((n + 2).factorial : ENNReal)⁻¹ * (Nat.factorial (n + 2) : ENNReal) = 1 :=
        ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
      calc
        _ = C * (ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
            ((((n + 2).factorial : ENNReal)⁻¹ * (Nat.factorial (n + 2) : ENNReal)) *
              K.nonIrrelevant.pretrimDegreeNorm κ s n)) := by ac_rfl
        _ = _ := by rw [hf, one_mul]

end TiltedIsing.Impl.RG
