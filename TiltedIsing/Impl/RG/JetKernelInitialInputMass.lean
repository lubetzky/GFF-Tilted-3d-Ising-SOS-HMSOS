-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialMomentNorm
public import TiltedIsing.Impl.RG.JetKernelTrimInputMass
import Mathlib.Tactic

/-! # Initial Taylor input masses inside the exact moment norm

All word sums and relative positions are retained. No degree factorial
is suppressed: these are estimates for raw initial masses.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Low quadratic words form a subfamily of the initial input mass. -/
theorem JetKernel.quadraticTrim_initial_inputMass_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) :
    (∑ b : Fin 2 → JetMultiIndex,
      if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, ∑' z : ℤ × ℤ,
        ENNReal.ofReal (s ^ (∑ i, (b i).order) *
          jetInitialMomentWeight κ s ![0, z]) *
          ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ else 0) ≤
      K.nonIrrelevant.initialMomentMass κ s 0 := by
  unfold JetKernel.initialMomentMass
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [tsum_fintype]
  rw [← (jetWordSplitEquiv 2).symm.sum_comp
    (fun a : Fin 2 → JetLeg => ∑' x : RGAnchoredPositionTuple 1,
      ENNReal.ofReal (‖K.nonIrrelevant.value 2 a x.val‖ *
        (s ^ jetWordOrder a * jetInitialMomentWeight κ s x.val)))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : (∑ i, (b i).order) < 2
  · rw [if_pos hb]
    apply Finset.sum_le_sum
    intro α _
    change _ ≤ ∑' x : RGAnchoredPositionTuple 1,
      ENNReal.ofReal (‖K.nonIrrelevant.value 2 (fun i => (α i, b i)) x.val‖ *
        (s ^ jetWordOrder (fun i => (α i, b i)) * jetInitialMomentWeight κ s x.val))
    have hn : ¬ jetIrrelevantWord (fun i => (α i, b i)) := by
      intro hh
      exact Nat.not_le_of_gt hb (hh.2.1 rfl)
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq
      (fun x : RGAnchoredPositionTuple 1 =>
        ENNReal.ofReal (‖K.nonIrrelevant.value 2 (fun i => (α i, b i)) x.val‖ *
          (s ^ jetWordOrder (fun i => (α i, b i)) * jetInitialMomentWeight κ s x.val)))]
    apply ENNReal.tsum_le_tsum
    intro z
    dsimp only [jetQuadraticRelativeEquiv, JetKernel.nonIrrelevant, jetWordOrder]
    rw [if_neg hn, ENNReal.ofReal_mul (norm_nonneg _)]
    exact le_of_eq (mul_comm _ _)

  · rw [if_neg hb]
    exact bot_le

/-- The zero-jet quartic input mass is controlled by the
non-irrelevant quartic pre-trimming degree norm, with exactly 4!. -/
theorem JetKernel.quarticTrim_initial_inputMass_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) :
    (∑ α : Fin 4 → Fin 4, ∑' z : RGAnchoredPositionTuple 3,
      ENNReal.ofReal (jetInitialMomentWeight κ s z.val) *
        ‖K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val‖ₑ) ≤
      K.nonIrrelevant.initialMomentMass κ s 2 := by
  unfold JetKernel.initialMomentMass
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [tsum_fintype]
  rw [← (jetWordSplitEquiv 4).symm.sum_comp
    (fun a : Fin 4 → JetLeg => ∑' x : RGAnchoredPositionTuple 3,
      ENNReal.ofReal (‖K.nonIrrelevant.value 4 a x.val‖ *
        (s ^ jetWordOrder a * jetInitialMomentWeight κ s x.val)))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro α _
  change _ ≤ ∑ b : Fin 4 → JetMultiIndex, ∑' x : RGAnchoredPositionTuple 3,
    ENNReal.ofReal (‖K.nonIrrelevant.value 4 (fun i => (α i, b i)) x.val‖ *
      (s ^ jetWordOrder (fun i => (α i, b i)) * jetInitialMomentWeight κ s x.val))
  have hn : ¬ jetIrrelevantWord (fun i => (α i, JetMultiIndex.zero)) := by
    intro hh
    have hh' := hh.2.2 rfl
    simpa [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero] using hh'
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3,
        ENNReal.ofReal (‖K.nonIrrelevant.value 4 (fun i => (α i, JetMultiIndex.zero)) x.val‖ *
          (s ^ jetWordOrder (fun i => (α i, JetMultiIndex.zero)) *
            jetInitialMomentWeight κ s x.val)) := by
      apply tsum_congr
      intro x
      simp only [nonIrrelevant, if_neg hn]
      simp only [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero,
        Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul]
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
    _ ≤ _ := Finset.single_le_sum
      (s := Finset.univ) (a := fun _ : Fin 4 => JetMultiIndex.zero)
      (f := fun b : Fin 4 → JetMultiIndex => ∑' x : RGAnchoredPositionTuple 3,
        ENNReal.ofReal (‖K.nonIrrelevant.value 4 (fun i => (α i, b i)) x.val‖ *
          (s ^ jetWordOrder (fun i => (α i, b i)) * jetInitialMomentWeight κ s x.val)))
      (fun _ _ => bot_le) (Finset.mem_univ _)

end TiltedIsing.Impl.RG
