-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumMass
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # The actual top fast kernel in the all-degree rooted moment norm -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- The full first-shell connected sum, including all retained degrees. -/
theorem topReservedMass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      (∑' d : ℕ, ∑' s : ℕ, ∑' i, topReservedMass a b p s d i) ≤
        ENNReal.ofReal (2 * B * |bareCoordinate a|) := by
  obtain ⟨r, B, hr, hB, H⟩ := topReservedMass_order_le b hb p
  refine ⟨r, B, hr, hB, fun a ha => ?_⟩
  have hη : 0 ≤ B * |bareCoordinate a| := by positivity
  have hsum : (∑' k : ℕ, ((1 : ℝ≥0∞) / 2) ^ k) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hdeg : (∑' d : ℕ, ((1 : ℝ≥0∞) / 2) ^ (2 * (d + 1))) ≤ 1 := by
    calc
      _ ≤ ∑' d : ℕ, ((1 : ℝ≥0∞) / 2) ^ (d + 1) :=
        ENNReal.tsum_le_tsum fun _ => pow_le_pow_right_of_le_one' (by norm_num) (by omega)
      _ = _ := by
        simp_rw [pow_succ, ENNReal.tsum_mul_right, hsum]
        simp only [one_div]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hcast : ENNReal.ofReal ((1 / 2 : ℝ)) = (1 : ℝ≥0∞) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc
    _ ≤ ∑' d : ℕ, ∑' s : ℕ, ENNReal.ofReal (B * |bareCoordinate a| *
        (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 * (d + 1))) :=
      ENNReal.tsum_le_tsum fun d => ENNReal.tsum_le_tsum fun s => H a ha s d
    _ = ENNReal.ofReal (B * |bareCoordinate a|) *
        (2 * ∑' d : ℕ, ((1 : ℝ≥0∞) / 2) ^ (2 * (d + 1))) := by
      have he (s d : ℕ) : ENNReal.ofReal (B * |bareCoordinate a| *
          (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 * (d + 1))) =
            (ENNReal.ofReal (B * |bareCoordinate a|) * ((1 : ℝ≥0∞) / 2) ^ s) *
              ((1 : ℝ≥0∞) / 2) ^ (2 * (d + 1)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hη (by positivity)), ENNReal.ofReal_mul hη,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), hcast]
      simp_rw [he, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum]
      rw [← mul_assoc]
    _ ≤ _ := by
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hdeg)).trans_eq ?_
      rw [mul_one, mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

private theorem outputSupportMoment_le {d s : ℕ} (w : RootedTopWord d)
    (D : PlaneWickDatum (s + 1) d) :
    planeTopSupportMoment (Finset.univ.image w.val) ≤
      planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val)) := by
  classical
  have h : Finset.univ.image w.val ⊆ Finset.univ.biUnion (planeTopDatumSupport D w.val) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact planeTopDatum_external_mem_union D w.val i
  unfold planeTopSupportMoment
  apply add_le_add_right
  exact Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image h))
    (Finset.finite_toSet _).isBounded

private theorem topFastCoefficient_weighted_le (a b : ℝ) (hb : 1 ≤ b) (p d : ℕ)
    (w : RootedTopWord d) :
    ENNReal.ofReal (b ^ (2 * (d + 1)) *
        planeTopSupportMoment (Finset.univ.image w.val) ^ p) *
        ‖planeFastContribution 0 (planeBare a) d w.val‖ₑ ≤
      ∑' s : ℕ, ∑' D : PlaneWickDatum (s + 1) d, topReservedMass a b p s d (w, D) := by
  let W := ENNReal.ofReal (b ^ (2 * (d + 1)) *
    planeTopSupportMoment (Finset.univ.image w.val) ^ p)
  change W * ‖planeFastContribution 0 (planeBare a) d w.val‖ₑ ≤ _
  rw [planeFastContribution]
  apply (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro s
  have ho : planeRawConnectedOrder 0 (planeBare a) s d w.val =
      ∑' D, planeTopWeightedWickDatum a Subtype.val (fun _ => 1) s (w, D) := by
    rw [planeRawConnectedOrder, ← tsum_mul_left]
    simp only [planeTopWeightedWickDatum, one_mul]
  rw [ho]
  refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro D
  unfold topReservedMass
  rw [ofReal_norm]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
    (outputSupportMoment_le w D) _) (by positivity)

/-- The generated fast part of the top successor has a joint degree
reserve and rooted spatial moment at one coupling radius. The complete
order and Wick-data sums are inside each coefficient. -/
theorem topFastKernel_weighted_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      (∑' d : ℕ, ∑' w : RootedTopWord d,
        ENNReal.ofReal (b ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.image w.val) ^ p) *
          ‖planeFastContribution 0 (planeBare a) d w.val‖ₑ) ≤
        ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, B, hr, hB, H⟩ := topReservedMass_le b hb p
  refine ⟨r, 2 * B, hr, by positivity, fun a ha => ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum fun d => ENNReal.tsum_le_tsum
    (topFastCoefficient_weighted_le a b hb p d)) ?_
  have he (d : ℕ) : (∑' w : RootedTopWord d, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + 1) d,
      topReservedMass a b p s d (w, D)) =
        ∑' s : ℕ, ∑' i : RootedTopWord d × PlaneWickDatum (s + 1) d,
          topReservedMass a b p s d i := by
    rw [ENNReal.tsum_comm]
    congr 1
    funext s
    rw [ENNReal.tsum_prod']
  simp_rw [he]
  exact H a ha

end TiltedIsing.Impl.Reference.GMT17Printed
