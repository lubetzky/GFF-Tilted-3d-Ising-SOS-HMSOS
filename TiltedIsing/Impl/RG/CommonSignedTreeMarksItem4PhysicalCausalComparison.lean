-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferenceDifference
import Mathlib.Tactic

/-! # The Taylor scalar feedback in the native comparison indices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

private theorem item4Physical_memory_succ_le (J : ℕ) (k : Fin J) :
    memory (3 / 4) J k.succ.val ≤ 2 * memory (3 / 4) J k.val := by
  have hk : k.val + 1 ≤ J := k.isLt
  have he : J - k.val = J - (k.val + 1) + 1 := by omega
  have hbase : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 4 : ℝ) ≤ 1))
  unfold memory
  change (2 : ℝ) ^ (-(3 / 4 : ℝ) * (↑(J - (k.val + 1)) : ℝ)) ≤
    2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (↑(J - k.val) : ℝ))
  have he' : -(3 / 4 : ℝ) * (↑(J - (k.val + 1)) : ℝ) =
      (3 / 4 : ℝ) + -(3 / 4 : ℝ) * (↑(J - k.val) : ℝ) := by
    conv_rhs => rw [he, Nat.cast_add, Nat.cast_one]
    ring
  rw [he', Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg (by norm_num) _)

/-- The difference between the Taylor scalar and a compared scalar at
the same quartics separates the fixed-ratio model error and the earlier
ratio feedback. The feedback keeps both quartic endpoints. This is the
scalar inequality of the proof of Lemma 5.23 [`lem:reference-localization-comparison`], given the fixed-ratio error. -/
theorem physicalItem4_referenceCausalComparison_of_fixedRatioError
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ → ∀ J (q zT zN : Fin (J + 1) → ℂ)
            (outT outN : ℂ) (E : ℝ),
            ‖q‖ < 4 * e → ‖zT‖ < η → ‖zN‖ < η → zT 0 = zN 0 →
            let A := movingNativeChart (P.O i y)
            outT = physicalT2ReferenceScalar A J q zT →
            ‖physicalT2ReferenceScalar A J q zN - outN‖ ≤ e * E →
            ‖outT - outN‖ ≤ e * E +
              C * e^2 * ∑ k : Fin J, memory (3 / 4) J k.val * ‖zT k.succ - zN k.succ‖
    := by
  obtain ⟨S, e₀, η, C, hS, he₀, hη, hC, hRef⟩ :=
    physicalItem4_referenceRatio_difference_on_member support hsupport
  refine ⟨S, e₀, η, 2 * C, hS, he₀, hη, by positivity, ?_⟩
  intro W s b P hs i y e he he' J q zT zN outT outN E hq hT hN h0 A hOut hFixed
  have h := hRef W s b P hs i y e he he' J q zN zT hq hN hT
  change ‖physicalT2ReferenceScalar A J q zT - physicalT2ReferenceScalar A J q zN‖ ≤
    C * e^2 * ∑ k : Fin (J + 1), memory (3 / 4) J k.val * ‖zT k - zN k‖ at h
  rw [Fin.sum_univ_succ] at h
  simp only [h0, sub_self, norm_zero, mul_zero, zero_add] at h
  have hEarlier : (∑ k : Fin J, memory (3 / 4) J k.succ.val * ‖zT k.succ - zN k.succ‖) ≤
      2 * ∑ k : Fin J, memory (3 / 4) J k.val * ‖zT k.succ - zN k.succ‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (item4Physical_memory_succ_le J k) (norm_nonneg _)
  let Y := physicalT2ReferenceScalar A J q zN
  calc
    ‖outT - outN‖ ≤ ‖outT - Y‖ + ‖Y - outN‖ := by
      rw [← sub_add_sub_cancel outT Y outN]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [hOut]
      have h' := h.trans (mul_le_mul_of_nonneg_left hEarlier (by positivity))
      simpa only [Y, add_comm, show ∀ t : ℝ, C * e^2 * (2 * t) = 2 * C * e^2 * t from fun _ => by ring]
        using add_le_add h' hFixed

end TiltedIsing.Impl.RG.Packet3
