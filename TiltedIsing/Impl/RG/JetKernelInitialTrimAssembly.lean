-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialInputMass
public import TiltedIsing.Impl.RG.JetKernelInitialQuadraticBound
public import TiltedIsing.Impl.RG.JetKernelInitialQuarticBound
public import TiltedIsing.Impl.RG.JetKernelTrimCoefficientAssembly
import Mathlib.Tactic

/-! # Initial trimming and the nonroot factorial reserve

 The factor six of the ordered coefficients
becomes three after using the source nonroot factorial. The input norm
here retains diameter weights; the source minimum-tree comparison is
separate and is not asserted by the intermediate norm definition.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Assembly of the actual initial Taylor coefficients in every degree. -/
theorem JetKernel.trimRelativeMass_initial_le_of_coefficientMass_bounds
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (κ s : ℝ) (C : ENNReal)
    (hq : (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
        ‖K.quadraticTrimCoefficient D k a y‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s ![0, y])) ≤
        C * K.nonIrrelevant.initialMomentMass κ s 0)
    (h4 : (∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3,
        ‖K.quarticTrimCoefficient D k a x.val‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s x.val)) ≤
        C * K.nonIrrelevant.initialMomentMass κ s 2)
    (n : ℕ) :
    jetRelativeMass (K.trimRelativeCoefficients D k) κ s (n + 1) ≤
      C * K.nonIrrelevant.initialMomentMass κ s n := by
  rcases n with _ | _ | _ | n
  · apply le_trans _ hq
    rw [jetRelativeMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq
      (fun x : RGAnchoredPositionTuple 1 =>
        ‖K.trimRelativeCoefficients D k 1 a x‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s x.val))]
    apply ENNReal.tsum_le_tsum
    intro y
    change ‖(if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
        K.quadraticTrimCoefficient D k a y else 0)‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s ![0, y]) ≤
      ‖K.quadraticTrimCoefficient D k a y‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s ![0, y])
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

/-- The complete initial bound follows from the two raw coefficient
bounds. The input sectors are partitioned before charging a constant. -/
theorem JetKernel.trim_initialMomentNorm_bound_of_coefficientMass_bounds
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (κ ρ s : ℝ) (hs : 0 ≤ s) (C : ENNReal) (hC : 1 ≤ 6 * C)
    (hq : (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
        ‖K.quadraticTrimCoefficient D k a y‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s ![0, y])) ≤
        (6 * C) * K.nonIrrelevant.initialMomentMass κ s 0)
    (h4 : (∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3,
        ‖K.quarticTrimCoefficient D k a x.val‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s x.val)) ≤
        (6 * C) * K.nonIrrelevant.initialMomentMass κ s 2) :
    (K.trim D k).normAt κ ρ s ≤ (3 * C) * K.initialMomentNorm κ ρ s := by
  have hd (n : ℕ) : (K.trim D k).degreeNorm κ s n ≤
      (3 * C) * ((Nat.factorial (n + 1) : ENNReal)⁻¹ * K.initialMomentMass κ s n) := by
    calc
      _ ≤ K.retainIrrelevant.degreeNorm κ s n +
          (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).degreeNorm κ s n :=
        JetKernel.add_degreeNorm_le _ _ κ s hs n
      _ ≤ (Nat.factorial (n + 2) : ENNReal)⁻¹ *
          K.retainIrrelevant.initialMomentMass κ s n +
          (Nat.factorial (n + 2) : ENNReal)⁻¹ *
            ((6 * C) * K.nonIrrelevant.initialMomentMass κ s n) :=
        add_le_add (K.retainIrrelevant.degreeNorm_le_initialMomentMass κ s hs n)
          ((JetKernel.ofRelative_degreeNorm_le p _ κ s n).trans
            (mul_le_mul_right
              (K.trimRelativeMass_initial_le_of_coefficientMass_bounds D k κ s (6 * C) hq h4 n) _))
      _ ≤ (Nat.factorial (n + 2) : ENNReal)⁻¹ * ((6 * C) *
          (K.retainIrrelevant.initialMomentMass κ s n + K.nonIrrelevant.initialMomentMass κ s n)) := by
        rw [mul_add, mul_add]
        apply add_le_add _ le_rfl
        apply mul_le_mul_right
        simpa only [one_mul] using mul_le_mul_left hC (K.retainIrrelevant.initialMomentMass κ s n)
      _ = ((Nat.factorial (n + 2) : ENNReal)⁻¹ * 6) * C * K.initialMomentMass κ s n := by
        rw [K.initialMomentMass_partition]
        ac_rfl
      _ ≤ _ := by
        have hh := mul_le_mul_left (mul_le_mul_left (jetInitial_factorial_reserve n) C)
          (K.initialMomentMass κ s n)
        convert hh using 1 <;> ac_rfl
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_right (hd n)
    (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)))

end TiltedIsing.Impl.RG
