-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimming
import Mathlib.Tactic

/-! # Trim under the physical change of field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem physicalT2_quadraticTrim_normalize [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (D : InfraredShellData) (j : ℕ) (ζ : ℂ) (a : Fin 2 → JetLeg)
    (x : ℤ × ℤ) :
    (V.normalize ζ).quadraticTrimCoefficient D j a x = ζ⁻¹ * V.quadraticTrimCoefficient D j a x := by
  classical
  unfold JetKernel.quadraticTrimCoefficient
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · simp only [JetKernel.normalize, show 2 / 2 = (1 : ℕ) by decide, pow_one,
      mul_assoc, tsum_mul_left]
  · rw [mul_zero]

private theorem physicalT2_quarticTrim_normalize [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (D : InfraredShellData) (j : ℕ) (ζ : ℂ) (a : Fin 4 → JetLeg)
    (x : Fin 4 → ℤ × ℤ) :
    (V.normalize ζ).quarticTrimCoefficient D j a x =
      ζ⁻¹^2 * V.quarticTrimCoefficient D j a x := by
  classical
  unfold JetKernel.quarticTrimCoefficient
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro y
    split_ifs
    · simp only [JetKernel.normalize, mul_assoc]
    · rw [mul_zero]
  · rw [mul_zero]

private theorem physicalT2_trimRelative_normalize [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (D : InfraredShellData) (j : ℕ) (ζ : ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    (V.normalize ζ).trimRelativeCoefficients D j n a x =
      ζ⁻¹^((n+1)/2) * V.trimRelativeCoefficients D j n a x := by
  classical
  rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
  · rw [mul_zero]
  · split_ifs
    · simpa only [show (0 + 1 + 1) / 2 = (1 : ℕ) by decide, pow_one] using
        physicalT2_quadraticTrim_normalize V D j ζ a (x.val 1)
    · rw [mul_zero]
  · rw [mul_zero]
  · split_ifs
    · exact physicalT2_quarticTrim_normalize V D j ζ a x.val
    · rw [mul_zero]
  · rw [mul_zero]

private theorem physicalT2_trimRestore_normalize [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (D : InfraredShellData) (j : ℕ) (ζ : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetRestoreRelative p ((V.normalize ζ).trimRelativeCoefficients D j) n a x =
      ζ⁻¹^(n/2) * jetRestoreRelative p (V.trimRelativeCoefficients D j) n a x := by
  classical
  cases n with
  | zero => simp [jetRestoreRelative]
  | succ n =>
    simp only [jetRestoreRelative, physicalT2_trimRelative_normalize]
    split_ifs
    · rw [mul_assoc]
    · rw [mul_zero]

/-- Taylor sampling, restoration and exterior projection all preserve the
number of fields. The physical field divisor therefore commutes exactly
with trimming, including the signed projection. -/
theorem physicalT2_trim_normalize [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) (D : InfraredShellData) (j : ℕ) (ζ : ℂ) :
    (V.normalize ζ).trim D j = (V.trim D j).normalize ζ
    := by
  classical
  apply JetKernel.ext_value
  funext n a x
  have h₁ : (V.normalize ζ).retainIrrelevant.value n a x =
      ζ⁻¹ ^ (n/2) * V.retainIrrelevant.value n a x := by
    simp only [JetKernel.retainIrrelevant, JetKernel.normalize]
    split_ifs <;> simp
  have h₂ : (JetKernel.ofRelative p ((V.normalize ζ).trimRelativeCoefficients D j)).value n a x =
      ζ⁻¹ ^ (n/2) * (JetKernel.ofRelative p (V.trimRelativeCoefficients D j)).value n a x := by
    simp only [JetKernel.ofRelative, JetKernel.ofOrdered, jetAntisymmetrize,
      physicalT2_trimRestore_normalize]
    let f := fun π : Equiv.Perm (Fin n) => (Equiv.Perm.sign π : ℂ) *
      jetRestoreRelative p (V.trimRelativeCoefficients D j) n (a ∘ π) (x ∘ π)
    have hsum : (∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
        (ζ⁻¹ ^ (n/2) * jetRestoreRelative p (V.trimRelativeCoefficients D j) n (a ∘ π) (x ∘ π))) =
        ζ⁻¹ ^ (n/2) * ∑ π, f π := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      dsimp only [f]
      ring
    rw [hsum]
    ring
  change (V.normalize ζ).retainIrrelevant.value n a x +
      (JetKernel.ofRelative p ((V.normalize ζ).trimRelativeCoefficients D j)).value n a x =
    ζ⁻¹ ^ (n/2) * (V.retainIrrelevant.value n a x +
      (JetKernel.ofRelative p (V.trimRelativeCoefficients D j)).value n a x)
  rw [h₁,h₂,mul_add]

end TiltedIsing.Impl.RG.Packet3
