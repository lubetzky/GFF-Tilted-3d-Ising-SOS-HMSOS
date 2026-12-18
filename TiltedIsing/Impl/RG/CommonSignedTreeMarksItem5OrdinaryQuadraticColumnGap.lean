-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSlopeCorrection

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSlopeCorrection
import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
import Mathlib.Tactic

/-! # Fixed-reference bounds for the separated local sine columns -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A single quadratic local column gains two sampler powers before
the outgoing quadratic engineering weight spends one. -/
private theorem quadraticTrim_normAt_gap_le_of_support [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → ∀ s : ℝ, 0 < s → infraredScale D k ≤ s / 2 →
        ∀ (p : Fin 2 → ℝ × ℝ) (J : JetKernel p),
          J.retainIrrelevant = JetKernel.zero p →
          (∀ n, n ≠ 2 → ∀ a x, J.value n a x = 0) →
          ∀ b : ℝ, let t := infraredScale D k
          (J.trim D k).normAt κ b t ≤
            ENNReal.ofReal (C * (t / s)) * J.normAt κ b s := by
  classical
  obtain ⟨c, hc, hh⟩ := wickQuadraticTrimCoefficient_mass_gap_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hh⟩ := hh κ hκ hκc
  refine ⟨6 * C, by positivity, ?_⟩
  intro D k hvalid s hs hgap p J hir hquad b t
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let f := J.trimRelativeCoefficients D k
  have hJ : J.trim D k = JetKernel.ofRelative p f := by
    unfold JetKernel.trim
    rw [hir]
    apply JetKernel.ext_value
    funext n a x
    change 0 + _ = _
    rw [zero_add]
  have hf (n : ℕ) (hn : n ≠ 1) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) :
      f n a z = 0 := by
    rcases n with _ | _ | _ | _ | n
    all_goals simp only [f, JetKernel.trimRelativeCoefficients]
    · contradiction
    · simp [JetKernel.quarticTrimCoefficient, hquad _ (by decide : 4 ≠ 2)]
  have hq := hh D k hvalid s hs hgap J
  have hrelative :
      jetRelativeMass f κ t 1 ≤ ENNReal.ofReal (6 * C * (t / s) ^ 2) *
        ((Nat.factorial 2 : ENNReal) * J.degreeNorm κ s 0) := by
    refine le_trans ?_ (hq.trans (mul_le_mul_right (quadraticTrim_inputMass_at_scale_le J κ s) _))
    rw [jetRelativeMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq]
    apply ENNReal.tsum_le_tsum
    intro y
    change ‖(if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
      J.quadraticTrimCoefficient D k a y else 0)‖ₑ * _ ≤ _
    split_ifs
    · exact le_rfl
    · simp
  let weight (n : ℕ) (u : ℝ) := ENNReal.ofReal (b ^ (n + 2) * u ^ ((n + 2 : ℝ) / 2 - 2))
  rw [hJ]
  calc
    _ ≤ ∑' n : ℕ, weight n t * (((n + 2).factorial : ENNReal)⁻¹ * jetRelativeMass f κ t (n + 1)) :=
      JetKernel.ofRelative_normAt_le p f κ b t
    _ = weight 0 t * ((Nat.factorial 2 : ENNReal)⁻¹ * jetRelativeMass f κ t 1) := by
      apply tsum_eq_single 0
      intro n hn
      simp only [jetRelativeMass, hf (n + 1) (by omega), enorm_zero, zero_mul, tsum_zero, mul_zero]
    _ ≤ weight 0 t * ((Nat.factorial 2 : ENNReal)⁻¹ *
        (ENNReal.ofReal (6 * C * (t / s) ^ 2) * ((Nat.factorial 2 : ENNReal) * J.degreeNorm κ s 0))) :=
      mul_le_mul_right (mul_le_mul_right hrelative _) _
    _ = ENNReal.ofReal (6 * C * (t / s)) * (weight 0 s * J.degreeNorm κ s 0) := by
      have hva : ((Nat.factorial 2 : ENNReal)⁻¹ * (Nat.factorial 2 : ENNReal)) = 1 :=
        ENNReal.inv_mul_cancel (by norm_num) (by simp)
      rw [show (Nat.factorial 2 : ENNReal)⁻¹ *
          (ENNReal.ofReal (6 * C * (t / s) ^ 2) * ((Nat.factorial 2 : ENNReal) * J.degreeNorm κ s 0)) =
          ENNReal.ofReal (6 * C * (t / s) ^ 2) *
            (((Nat.factorial 2 : ENNReal)⁻¹ * (Nat.factorial 2 : ENNReal)) * J.degreeNorm κ s 0)
          by ac_rfl, hva, one_mul]
      unfold weight
      norm_num only [Nat.zero_add, Nat.cast_zero, zero_add, show (2 : ℝ) / 2 - 2 = -1 by norm_num,
        Real.rpow_neg_one]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [ht.ne', hs.ne']
    _ ≤ _ := mul_le_mul_right (ENNReal.le_tsum (f := fun n => weight n s * J.degreeNorm κ s n) 0) _

end TiltedIsing.Impl.RG.Packet3
