-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPinnedMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPinnedMass
import Mathlib.Tactic

/-! # The degree reserve under the actual second field normalization

Normalization spends a fixed factor in the field weight. The only
additional budget is the mass of the finite kinetic stencil.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- The degree-two subtraction in the prepared native kernel. -/
noncomputable def planeKineticOnly (K : PlaneKernel) : PlaneKernel
  | 0, w => planeKineticKernel K w
  | _ + 1, _ => 0

private theorem planeWordMomentActivity_prepared_le (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (hz : ‖planeRatio K‖ ≤ 1 / 2) (V : PlaneTopBareVertex) :
    planeWordMomentActivity (planePrepared K) b p V ≤
      planeWordMomentActivity K (2 * b) p V +
        planeWordMomentActivity (planeKineticOnly K) (2 * b) p V := by
  let z := planeRatio K
  have hz₂ : ‖(1 + z)⁻¹‖ ≤ 2 := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  obtain ⟨d, w⟩ := V
  let n := 2 * (d + 1)
  let T := planeTopSupportMoment (planeTopBareVertexSupport ⟨d, w⟩) ^ p
  have hT : 0 ≤ T := by unfold T planeTopSupportMoment; positivity
  have hn : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ n := by
    exact pow_le_pow_right₀ (by norm_num) (by dsimp only [n]; omega)
  have hP : ‖planePrepared K d w‖ ≤
      2 ^ (d + 1) * (‖K d w‖ + ‖planeKineticOnly K d w‖) := by
    cases d with
    | zero =>
      simp only [planePrepared, planeKineticOnly, norm_mul, zero_add, pow_one]
      exact mul_le_mul hz₂ (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
    | succ d =>
      simp only [planePrepared, planeKineticOnly, norm_mul, norm_pow, norm_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz₂ _) (norm_nonneg _)
  have hm :
      (b ^ n * T) * ‖planePrepared K d w‖ ≤
        ((2 * b) ^ n * T) * (‖K d w‖ + ‖planeKineticOnly K d w‖) := by
    calc
      _ ≤ (b ^ n * T) * ((2 : ℝ) ^ n * (‖K d w‖ + ‖planeKineticOnly K d w‖)) :=
        mul_le_mul_of_nonneg_left (hP.trans
          (mul_le_mul_of_nonneg_right hn (by positivity))) (mul_nonneg (pow_nonneg hb _) hT)
      _ = _ := by rw [mul_pow]; ring
  unfold planeWordMomentActivity
  simp only [← ofReal_norm]
  change ENNReal.ofReal (b ^ n * T) * _ ≤
    ENNReal.ofReal ((2 * b) ^ n * T) * _ + ENNReal.ofReal ((2 * b) ^ n * T) * _
  rw [← mul_add, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hb _) hT),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hb) _) hT)]
  exact ENNReal.ofReal_le_ofReal hm

/-- The real normalization and kinetic subtraction pass to the
pinned support activity at reserve `2*b` on the half-disc. -/
theorem planePrepared_pinned_support_mass_le (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (hz : ‖planeRatio K‖ ≤ 1 / 2) (g : Leg) :
    (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity (planePrepared K) b p S.val) ≤
      (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity K (2 * b) p S.val) +
      (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity (planeKineticOnly K) (2 * b) p S.val) := by
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro S
  unfold planeMomentSupportActivity firstTreeSupportActivity
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun V => planeWordMomentActivity_prepared_le K b hb p hz V.val

/-- Support activities satisfy the triangle inequality at each root. -/
theorem planeMomentSupportActivity_add_le (K L : PlaneKernel) (b : ℝ) (p : ℕ) (S : Finset Leg) :
    planeMomentSupportActivity (K + L) b p S ≤
      planeMomentSupportActivity K b p S + planeMomentSupportActivity L b p S := by
  unfold planeMomentSupportActivity firstTreeSupportActivity
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro V
  unfold planeWordMomentActivity
  rw [← mul_add]
  exact mul_le_mul' le_rfl (enorm_add_le _ _)

/-- The bare part of the actual incoming potential obeys the same
pinned bounds with the moment on the support of the ordered word. -/
theorem planeBare_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (planeBare a) b p S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, h⟩ := planeTopBareSupportActivity_pinned b hb p
  refine ⟨r, C, hr, hC, fun a ha g => ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum fun S => ?_) (h a ha g)
  unfold planeMomentSupportActivity planeTopBareSupportActivity firstTreeSupportActivity
  apply ENNReal.tsum_le_tsum
  intro V
  unfold planeWordMomentActivity planeTopBareVertexMass
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold planeTopSupportMoment; positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
    (planeTopSupportMoment_image_le V.val.2) _

/-- Generated top input before field normalization. The entire bare
carry and the signed top fast output obey one pinned activity bound. -/
theorem secondUnnormalizedKernel_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (planeBare a + planeFastContribution 0 (planeBare a))
          b p S.val) ≤ ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, h₁⟩ := planeBare_pinned_support_mass_le b hb p
  obtain ⟨r₂, C₂, hr₂, hC₂, h₂⟩ := topFastKernel_pinned_support_mass_le b hb p
  refine ⟨min r₁ r₂, C₁ + C₂, lt_min hr₁ hr₂, add_nonneg hC₁ hC₂, fun a ha g => ?_⟩
  refine (ENNReal.tsum_le_tsum (fun S : {S : Finset Leg // g ∈ S} =>
    planeMomentSupportActivity_add_le (planeBare a) (planeFastContribution 0 (planeBare a)) b p
      S.val)).trans ?_
  rw [ENNReal.tsum_add]
  refine (add_le_add (h₁ a (ha.trans (min_le_left _ _)) g)
    (h₂ a (ha.trans (min_le_right _ _)) g)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
