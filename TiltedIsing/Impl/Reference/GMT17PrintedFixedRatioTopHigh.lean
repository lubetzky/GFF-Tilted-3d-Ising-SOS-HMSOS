-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentShellOneSeed
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import all TiltedIsing.Impl.Reference.GMT17NativeChartSecondBareMass
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import Mathlib.Tactic

/-! # The quadratic high-degree bare mass on the original contour addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem printedBareTerm_high_joined_le_reference (a a₀ κ b s : ℝ)
    (h₀ : 0 < bareCoordinate a₀) (ha : |bareCoordinate a| ≤ bareCoordinate a₀)
    (e : BareEndpoint) :
    wickJoinedNormAt (chartHigherDegree (printedPreparedBareTerm a e)) κ b s ≤
      ENNReal.ofReal ((|bareCoordinate a| / bareCoordinate a₀) ^ 2) *
        wickJoinedNormAt (printedPreparedBareTerm a₀ e) κ b s := by
  let c := (|bareCoordinate a| / bareCoordinate a₀) ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  unfold wickJoinedNormAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  let A := ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ENNReal)⁻¹
  let W (l : Fin (n + 2) → JetLeg) (x : RGAnchoredPositionTuple (n + 1)) :=
    ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val)))
  let F (l : Fin (n + 2) → JetLeg) (x : RGAnchoredPositionTuple (n + 1)) :=
    ‖(chartHigherDegree (printedPreparedBareTerm a e)).value (n + 2) l x.val‖ₑ
  let G (l : Fin (n + 2) → JetLeg) (x : RGAnchoredPositionTuple (n + 1)) :=
    ‖(printedPreparedBareTerm a₀ e).value (n + 2) l x.val‖ₑ
  change A * (∑' l, ∑' x, W l x * F l x) ≤ ENNReal.ofReal c * (A * (∑' l, ∑' x, W l x * G l x))
  rw [mul_left_comm (ENNReal.ofReal c) A]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  rw [mul_left_comm (ENNReal.ofReal c) (W l x)]
  refine mul_le_mul_right ?_ _
  dsimp only [F, G]
  simp only [chartHigherDegree]
  by_cases hn : 4 < n + 2
  · rw [ite_eq_left hn]
    simp only [printedPreparedBareTerm]
    split
    · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (chartBare_sector_norm_le_of_activity a a₀ hn h₀ ha l x.val)
    · simp
  · rw [ite_eq_right hn, enorm_zero]
    exact zero_le

/-- The bare contour family pays two activity factors above degree
four, in the joined spatial norm and on the original bare addresses. -/
theorem printedPreparedTopInput_high_joinedMass (κ b s : ℝ)
    (hκ : 0 < κ) (hb : 1 ≤ b) (hs : 0 < s) :
    ∃ r Q : ℝ, 0 < r ∧ 0 < Q ∧ ∀ a : ℝ, |a| ≤ r →
      let U := printedPreparedTopInput a
      (∑' i, wickJoinedNormAt (chartHigherDegree (U.term i)) κ b s) ≤ ENNReal.ofReal (Q * |a| ^ 2) := by
  let ε : ConditionalRGDegreeParameter := ⟨min b⁻¹ (1 / 2), by
    refine ⟨lt_min (inv_pos.mpr (zero_lt_one.trans_le hb)) (by norm_num), ?_⟩
    exact (min_le_right _ _).trans_lt (by norm_num)⟩
  let S : {x : ℝ // 0 < x} := ⟨s, hs⟩
  let K : {x : ℝ // 0 < x} := ⟨κ, hκ⟩
  obtain ⟨r, C, hr, hC, H⟩ := chartPhysicalBare_endpointNorm_le ε S K
  let R := min (32 * r) 1
  have hR : 0 < R := lt_min (by positivity) zero_lt_one
  let a₀ := plaquetteParameter R
  have h₀ : bareCoordinate a₀ = R := bareCoordinate_plaquetteParameter
    (by dsimp only [R]; linarith [min_le_right (32 * r) (1 : ℝ)])
  have hbε : b ≤ ε.val⁻¹ := by
    have h : ε.val ≤ b⁻¹ := min_le_left _ _
    simpa only [inv_inv] using inv_anti₀ ε.property.1 h
  have hact₀ : |bareCoordinate a₀| / 32 ≤ r := by
    rw [h₀, abs_of_pos hR, div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
    exact (min_le_left _ _).trans_eq (mul_comm 32 r)
  let Y := C * (R / 32)
  have hRef : wickJoinedNormAt (chartCellBare a₀) κ b s ≤ ENNReal.ofReal Y := by
    rw [← chartPhysicalBare_toJetKernel a₀]
    refine (wickJoinedNormAt_toJetKernel_le_endpointNorm (chartPhysicalBare a₀) ε S K b
      (zero_le_one.trans hb) hbε).trans ?_
    simpa only [h₀, abs_of_pos hR, Y] using H a₀ hact₀
  let r₁ := min 1 (R / 64)
  refine ⟨r₁, (64 / R) ^ 2 * Y, lt_min zero_lt_one (by positivity), by dsimp only [Y]; positivity, ?_⟩
  intro a ha U
  have ha₁ : |a| ≤ 1 := ha.trans (min_le_left _ _)
  have hcoord : |bareCoordinate a| ≤ 64 * |a| := by
    have h := Real.abs_exp_sub_one_le ha₁
    rw [bareCoordinate, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
    nlinarith only [h]
  have hact : |bareCoordinate a| ≤ bareCoordinate a₀ := by
    rw [h₀]
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mp (ha.trans (min_le_right _ _))
    linarith only [hcoord, h]
  let c := (|bareCoordinate a| / bareCoordinate a₀) ^ 2
  change (∑' e : BareEndpoint, wickJoinedNormAt (chartHigherDegree (printedPreparedBareTerm a e)) κ b s) ≤ _
  refine (ENNReal.tsum_le_tsum (fun e => printedBareTerm_high_joined_le_reference a a₀ κ b s
    (h₀.symm ▸ hR) hact e)).trans ?_
  rw [ENNReal.tsum_mul_left, printedPreparedBareTerm_joinedMass]
  refine (mul_le_mul_right hRef _).trans ?_
  change ENNReal.ofReal c * ENNReal.ofReal Y ≤ _
  rw [← ENNReal.ofReal_mul (by dsimp only [c]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : c ≤ (64 / R) ^ 2 * |a| ^ 2 := by
    rw [← mul_pow]
    have h' : |bareCoordinate a| / R ≤ (64 / R) * |a| :=
      (div_le_div_of_nonneg_right hcoord hR.le).trans_eq (by ring)
    simpa only [c, h₀] using pow_le_pow_left₀ (by positivity : 0 ≤ |bareCoordinate a| / R) h' 2
  calc
    _ ≤ ((64 / R) ^ 2 * |a| ^ 2) * Y := mul_le_mul_of_nonneg_right hpow (by dsimp only [Y]; positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
