-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSectorPartition
public import TiltedIsing.Impl.RG.JetKernelPretrimComparison
public import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
public import TiltedIsing.Impl.RG.JetKernelWordMass
import Mathlib.Tactic

/-!
# Taylor input masses inside the pre-trimming norm
 The low derivative words are subfamilies of the
non-irrelevant input word sum. The source's degree factorial is
retained exactly in these inclusions.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- The low quadratic input mass is controlled by the non-irrelevant
quadratic pre-trimming degree norm, with exactly its factorial. -/
theorem JetKernel.quadraticTrim_inputMass_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) :
    (∑ b : Fin 2 → JetMultiIndex,
      if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, ∑' z : ℤ × ℤ,
        ENNReal.ofReal ((s / 2) ^ (∑ i, (b i).order) *
          jetPositionWeight κ s ![0, z]) *
          ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ else 0) ≤
      (Nat.factorial 2 : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s 0 := by
  rw [K.nonIrrelevant.pretrimDegreeNorm_eq_at_zero κ s 0]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  rw [tsum_fintype]
  rw [← (jetWordSplitEquiv 2).symm.sum_comp
    (fun a : Fin 2 → JetLeg => ∑' x : RGAnchoredPositionTuple 1,
      ENNReal.ofReal (‖K.nonIrrelevant.value 2 a x.val‖ *
        ((s / 2) ^ jetWordOrder a * jetPositionWeight κ s x.val)))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : (∑ i, (b i).order) < 2
  · rw [if_pos hb]
    apply Finset.sum_le_sum
    intro α _
    change _ ≤ ∑' x : RGAnchoredPositionTuple 1,
      ENNReal.ofReal (‖K.nonIrrelevant.value 2 (fun i => (α i, b i)) x.val‖ *
        ((s / 2) ^ jetWordOrder (fun i => (α i, b i)) * jetPositionWeight κ s x.val))
    have hn : ¬ jetIrrelevantWord (fun i => (α i, b i)) := by
      intro hh
      exact Nat.not_le_of_gt hb (hh.2.1 rfl)
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq
      (fun x : RGAnchoredPositionTuple 1 =>
        ENNReal.ofReal (‖K.nonIrrelevant.value 2 (fun i => (α i, b i)) x.val‖ *
          ((s / 2) ^ jetWordOrder (fun i => (α i, b i)) * jetPositionWeight κ s x.val)))]
    apply ENNReal.tsum_le_tsum
    intro z
    change ENNReal.ofReal ((s / 2) ^ (∑ i, (b i).order) *
        jetPositionWeight κ s ![0, z]) * ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ ≤
      ENNReal.ofReal (‖(if jetIrrelevantWord (fun i => (α i, b i)) then 0 else
        K.value 2 (fun i => (α i, b i)) ![0, z])‖ *
          ((s / 2) ^ (∑ i, (b i).order) * jetPositionWeight κ s ![0, z]))
    rw [if_neg hn, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
  · rw [if_neg hb]
    exact bot_le

/-- The zero-jet quartic input mass is controlled by the
non-irrelevant quartic pre-trimming degree norm, with exactly 4!. -/
theorem JetKernel.quarticTrim_inputMass_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) :
    (∑ α : Fin 4 → Fin 4, ∑' z : RGAnchoredPositionTuple 3,
      ENNReal.ofReal (jetPositionWeight κ s z.val) *
        ‖K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val‖ₑ) ≤
      (Nat.factorial 4 : ENNReal) * K.nonIrrelevant.pretrimDegreeNorm κ s 2 := by
  rw [K.nonIrrelevant.pretrimDegreeNorm_eq_at_zero κ s 2]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  rw [tsum_fintype]
  rw [← (jetWordSplitEquiv 4).symm.sum_comp
    (fun a : Fin 4 → JetLeg => ∑' x : RGAnchoredPositionTuple 3,
      ENNReal.ofReal (‖K.nonIrrelevant.value 4 a x.val‖ *
        ((s / 2) ^ jetWordOrder a * jetPositionWeight κ s x.val)))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro α _
  change _ ≤ ∑ b : Fin 4 → JetMultiIndex, ∑' x : RGAnchoredPositionTuple 3,
    ENNReal.ofReal (‖K.nonIrrelevant.value 4 (fun i => (α i, b i)) x.val‖ *
      ((s / 2) ^ jetWordOrder (fun i => (α i, b i)) * jetPositionWeight κ s x.val))
  have hn : ¬ jetIrrelevantWord (fun i => (α i, JetMultiIndex.zero)) := by
    intro hh
    have hh' := hh.2.2 rfl
    simpa [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero] using hh'
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3,
        ENNReal.ofReal (‖K.nonIrrelevant.value 4 (fun i => (α i, JetMultiIndex.zero)) x.val‖ *
          ((s / 2) ^ jetWordOrder (fun i => (α i, JetMultiIndex.zero)) *
            jetPositionWeight κ s x.val)) := by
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
          ((s / 2) ^ jetWordOrder (fun i => (α i, b i)) * jetPositionWeight κ s x.val)))
      (fun _ _ => bot_le) (Finset.mem_univ _)

end TiltedIsing.Impl.RG
