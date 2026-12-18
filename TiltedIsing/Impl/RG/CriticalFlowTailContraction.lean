-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowBackwardTail
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! # Critical-flow fixed points in weighted coordinates (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section

open Function

namespace TiltedIsing.Impl.RG

/-- The common decay ratio 2⁻ʳ for the histories. -/
@[expose] noncomputable def criticalTailRatio : ℝ := (2 : ℝ) ^ (-criticalHistoryExponent)

theorem criticalTailRatio_pos : 0 < criticalTailRatio :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem criticalTailRatio_lt_one : criticalTailRatio < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · norm_num
  · norm_num [criticalHistoryExponent]

/-- Identify the sequence weight with the decay in the source estimates. -/
theorem criticalTailRatio_pow_eq (j : ℕ) :
    criticalTailRatio ^ j = (2 : ℝ) ^ (-(criticalHistoryExponent * (j : ℝ))) := by
  unfold criticalTailRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul]

theorem criticalTailHalf_nonneg : 0 ≤ criticalTailRatio / 2 :=
  div_nonneg criticalTailRatio_pos.le (by norm_num)

theorem criticalTailHalf_lt_one : criticalTailRatio / 2 < 1 := by
  linarith [criticalTailRatio_lt_one]

/-- The geometric operator bound in the source max norm, the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. -/
@[expose] noncomputable def criticalTailConstant : ℝ :=
  max ((2 - criticalTailRatio)⁻¹) (max criticalFlowHistoryDecayConstant 1)

variable {Eν Ev : Type*} [NormedAddCommGroup Eν] [NormedAddCommGroup Ev]

/-- The coordinates are the relevant jet, marginal jet and quartic increment
multiplied by the history weight at each scale. -/
abbrev CriticalTailCoordinates (Eν Ev : Type*) [NormedAddCommGroup Eν] [NormedAddCommGroup Ev] :=
  CriticalBoundedSequence Eν × CriticalBoundedSequence Ev × CriticalBoundedSequence ℝ

variable [NormedSpace ℝ Eν] [NormedSpace ℝ Ev] [CompleteSpace Eν] [CompleteSpace Ev]

/-- The backward operator of the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] in coordinates multiplied by
the history weight. The quartic forcing is already an increment. -/
@[expose] noncomputable def criticalBackwardOperator (f : CriticalTailCoordinates Eν Ev) :
    CriticalTailCoordinates Eν Ev :=
  ((-1 / 2 : ℝ) • criticalGeometricTail criticalTailHalf_nonneg criticalTailHalf_lt_one f.1,
    -criticalGeometricTail criticalTailRatio_pos.le criticalTailRatio_lt_one f.2.1, f.2.2)

omit [CompleteSpace Eν] [CompleteSpace Ev] in
theorem criticalBackwardOperator_norm_le (f : CriticalTailCoordinates Eν Ev) :
    ‖criticalBackwardOperator f‖ ≤ criticalTailConstant * ‖f‖ := by
  have hν : (1 / 2 : ℝ) * (1 - criticalTailRatio / 2)⁻¹ = (2 - criticalTailRatio)⁻¹ := by
    have h := criticalTailRatio_lt_one
    field_simp
  have hK : 0 ≤ criticalTailConstant :=
    zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hνf : ‖f.1‖ ≤ ‖f‖ := le_max_left _ _
  have hvf : ‖f.2.1‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hmf : ‖f.2.2‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)
  change max ‖(-1 / 2 : ℝ) • criticalGeometricTail _ _ f.1‖
    (max ‖-criticalGeometricTail _ _ f.2.1‖ ‖f.2.2‖) ≤ _
  rw [max_le_iff, max_le_iff, norm_smul, norm_neg]
  norm_num only [Real.norm_eq_abs, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0), neg_div, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (1 / 2 : ℝ) * ((1 - criticalTailRatio / 2)⁻¹ * ‖f.1‖) :=
        mul_le_mul_of_nonneg_left
          (criticalGeometricTail_norm_le criticalTailHalf_nonneg criticalTailHalf_lt_one f.1)
          (by norm_num)
      _ = (2 - criticalTailRatio)⁻¹ * ‖f.1‖ := by rw [← mul_assoc, hν]
      _ ≤ criticalTailConstant * ‖f‖ :=
        mul_le_mul (le_max_left _ _) hνf (norm_nonneg _) hK
  · exact (criticalGeometricTail_norm_le criticalTailRatio_pos.le
      criticalTailRatio_lt_one f.2.1).trans
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hvf (norm_nonneg _) hK)
  · calc
      _ ≤ 1 * ‖f‖ := by simpa using hmf
      _ ≤ criticalTailConstant * ‖f‖ :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

theorem criticalBackwardOperator_sub (f g : CriticalTailCoordinates Eν Ev) :
    criticalBackwardOperator (f - g) = criticalBackwardOperator f - criticalBackwardOperator g := by
  apply Prod.ext
  · simp only [criticalBackwardOperator, Prod.fst_sub, criticalGeometricTail_sub, smul_sub]
  · apply Prod.ext
    · simp only [criticalBackwardOperator, Prod.fst_sub, Prod.snd_sub,
        criticalGeometricTail_sub, neg_sub_neg, neg_sub]
    · rfl

/-- The estimates in the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] for a forcing map in weighted coordinates. -/
theorem criticalBackwardOperator_contracts_of_betaBounds
    (F : CriticalTailCoordinates Eν Ev → CriticalTailCoordinates Eν Ev)
    {ρ B L : ℝ} (hρ : 0 ≤ ρ)
    (hsize : ∀ x, ‖x‖ ≤ ρ → ‖F x‖ ≤ B)
    (hlip : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hB : criticalTailConstant * B ≤ ρ / 2) (hL : criticalTailConstant * L ≤ 1 / 2) :
    (∀ x, ‖x‖ ≤ ρ → ‖criticalBackwardOperator (F x)‖ ≤ ρ) ∧
      (∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
        ‖criticalBackwardOperator (F x) - criticalBackwardOperator (F y)‖ ≤
          (1 / 2) * ‖x - y‖) := by
  have hK : 0 ≤ criticalTailConstant :=
    zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
  · exact (criticalBackwardOperator_norm_le (F x)).trans
      ((mul_le_mul_of_nonneg_left (hsize x hx) hK).trans (hB.trans (by linarith)))
  · rw [← criticalBackwardOperator_sub]
    calc
      _ ≤ criticalTailConstant * ‖F x - F y‖ := criticalBackwardOperator_norm_le _
      _ ≤ criticalTailConstant * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hlip x y hx hy) hK
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- Banach's argument and the flat-history estimate from the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`].
The bound at the fixed point uses the forcing at the flat history. -/
theorem criticalBackwardOperator_fixedPoint_of_betaBounds
    (F : CriticalTailCoordinates Eν Ev → CriticalTailCoordinates Eν Ev)
    {ρ B L : ℝ} (hρ : 0 ≤ ρ)
    (hsize : ∀ x, ‖x‖ ≤ ρ → ‖F x‖ ≤ B)
    (hlip : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hB : criticalTailConstant * B ≤ ρ / 2) (hL : criticalTailConstant * L ≤ 1 / 2) :
    ∃ x, ‖x‖ ≤ ρ ∧ criticalBackwardOperator (F x) = x ∧
      (∀ y, ‖y‖ ≤ ρ → criticalBackwardOperator (F y) = y → y = x) ∧
      ‖x‖ ≤ 2 * (criticalTailConstant * ‖F 0‖) := by
  let T := criticalBackwardOperator ∘ F
  let S := Metric.closedBall (0 : CriticalTailCoordinates Eν Ev) ρ
  have hmem (x : CriticalTailCoordinates Eν Ev) : x ∈ S ↔ ‖x‖ ≤ ρ := by
    simp [S, Metric.mem_closedBall, dist_zero_right]
  have h := criticalBackwardOperator_contracts_of_betaBounds F hρ hsize hlip hB hL
  have hself : Set.MapsTo T S S := fun x hx => (hmem _).mpr (h.1 x ((hmem _).mp hx))
  have hcontract : ContractingWith (1 / 2) (hself.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T x.val - T y.val‖ ≤ ((↑(1 / 2 : NNReal) : ℝ)) * ‖x.val - y.val‖
    exact_mod_cast h.2 x.val y.val ((hmem _).mp x.property) ((hmem _).mp y.property)
  have h0 : 0 ∈ S := (hmem _).mpr (by simpa using hρ)
  obtain ⟨x, hx, hTx, _, _⟩ := hcontract.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hself h0 (edist_ne_top _ _)
  have hxeq : T x = x := hTx
  refine ⟨x, (hmem _).mp hx, hxeq, ?_, ?_⟩
  · intro y hy hTy
    have hd := h.2 y x hy ((hmem _).mp hx)
    change ‖T y - T x‖ ≤ _ at hd
    rw [show T y = y from hTy, hxeq] at hd
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - x)]))
  · have hd := h.2 x 0 ((hmem _).mp hx) ((hmem _).mp h0)
    change ‖T x - T 0‖ ≤ _ at hd
    rw [hxeq, sub_zero] at hd
    have ht : ‖x‖ ≤ ‖x - T 0‖ + ‖T 0‖ := by
      simpa using norm_add_le (x - T 0) (T 0)
    have hf := criticalBackwardOperator_norm_le (F 0)
    change ‖T 0‖ ≤ _ at hf
    linarith

end TiltedIsing.Impl.RG
