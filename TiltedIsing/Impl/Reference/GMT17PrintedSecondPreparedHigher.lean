-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopHigherMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedMass
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import Mathlib.Tactic

/-! # The sextic-and-higher portion of the actual second input

The single-contraction quartic at the second shell comes from this
portion. Its pinned mass is quadratic in the bare coupling because
the bare four-leg carry is absent and the fast top output starts at
order two in every degree above two.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- Retain the sextic and higher point coefficients. -/
def planeHighPart (K : PlaneKernel) : PlaneKernel :=
  fun d w => if 2 ≤ d then K d w else 0

theorem planeHighPart_alternating_of_alternating {K : PlaneKernel} (hK : PlaneAlternating K) :
    PlaneAlternating (planeHighPart K) := by
  intro d w σ
  by_cases hd : 2 ≤ d <;> simp [planeHighPart, hd, hK d w σ]

private theorem topFastHighPart_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r → ∀ g : Leg,
      (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (planeHighPart (planeFastContribution 0 (planeBare a))) b p S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a| ^ 2) := by
  obtain ⟨r, C, hr, hC, H⟩ := topFastKernel_higher_weighted_mass_le (2 * b) (by linarith) p
  refine ⟨r, C, hr, hC, fun a ha g => ?_⟩
  let K := planeFastContribution 0 (planeBare a)
  have hT : PlaneTranslationInvariant (planeHighPart K) := by
    intro d w t
    by_cases h : 2 ≤ d <;> simp [planeHighPart, h, planeFastContribution_top_translationInvariant a d w t, K]
  refine (planeMomentSupportActivity_pinned_le_of_rooted (planeHighPart K)
    (planeHighPart_alternating_of_alternating (planeFastContribution_top_alternating a))
    hT b hb p g).trans ?_
  let F (d : ℕ) :=
    ∑' w : RootedTopWord d, planeWordMomentActivity K (2 * b) p ⟨d, w.val⟩
  have hD (d : ℕ) :
      (∑' w : RootedTopWord d, planeWordMomentActivity (planeHighPart K) (2 * b) p ⟨d, w.val⟩) =
        Set.indicator {d : ℕ | 2 ≤ d} F d := by
    by_cases h : 2 ≤ d <;> simp [Set.indicator, planeWordMomentActivity, planeHighPart, F, h]
  simp_rw [hD]
  rw [← tsum_subtype]
  exact (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun d : {d : ℕ // 2 ≤ d} => (⟨d.val, by omega⟩ : {d : ℕ // 1 ≤ d}))
    (fun _ _ h => Subtype.ext (congrArg (fun d : {d : ℕ // 1 ≤ d} => d.val) h))
    (fun d : {d : ℕ // 1 ≤ d} => F d.val)).trans (H a ha)

private theorem planeBareHighPart_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r → ∀ g : Leg,
      (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (planeHighPart (planeBare a)) b p S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a| ^ 2) := by
  obtain ⟨r₀, C, hr₀, hC, H⟩ := planeBare_pinned_support_mass_le b hb p
  let r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  let a₀ := plaquetteParameter r
  have h₀ : bareCoordinate a₀ = r :=
    bareCoordinate_plaquetteParameter ((min_le_right r₀ (1 : ℝ)).trans_lt (by norm_num))
  have ha₀ : |bareCoordinate a₀| ≤ r₀ := by
    rw [h₀, abs_of_pos hr]
    exact min_le_left _ _
  refine ⟨r, C / r, hr, by positivity, fun a ha g => ?_⟩
  let t := |bareCoordinate a| / r
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have ht : t ≤ 1 := (div_le_one hr).mpr ha
  have hword (V : PlaneTopBareVertex) :
      planeWordMomentActivity (planeHighPart (planeBare a)) b p V ≤
        ENNReal.ofReal (t ^ 2) * planeWordMomentActivity (planeBare a₀) b p V := by
    have hreal : ‖planeHighPart (planeBare a) V.1 V.2‖ ≤ t ^ 2 * ‖planeBare a₀ V.1 V.2‖ := by
      by_cases hd : 2 ≤ V.1
      · simp only [planeHighPart, hd, ite_true, planeBare_eq_coordinate_pow_mul, norm_mul,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, h₀, abs_of_pos hr]
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [← show t * r = |bareCoordinate a| from div_mul_cancel₀ _ hr.ne', mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht₀ ht hd) (pow_nonneg hr.le _)
      · rw [planeHighPart, ite_eq_right hd, norm_zero]
        positivity
    unfold planeWordMomentActivity
    simp only [← ofReal_norm]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg t)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hreal)
  calc
    _ ≤ ENNReal.ofReal (t ^ 2) *
        ∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity (planeBare a₀) b p S.val := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro S
      unfold planeMomentSupportActivity firstTreeSupportActivity
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun V => hword V.val
    _ ≤ ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (C * |bareCoordinate a₀|) :=
      mul_le_mul' le_rfl (H a₀ ha₀ g)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (sq_nonneg t), h₀, abs_of_pos hr]
      dsimp only [t]
      congr 1
      field_simp [hr.ne']

private theorem planeHighPrepared_pinned_support_mass_le (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (hz : ‖planeRatio K‖ ≤ 1 / 2) (g : Leg) :
    (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity
      (planeHighPart (planePrepared K)) b p S.val) ≤
      ∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity (planeHighPart K) (2 * b) p S.val := by
  apply ENNReal.tsum_le_tsum
  intro S
  unfold planeMomentSupportActivity firstTreeSupportActivity
  apply ENNReal.tsum_le_tsum
  intro V
  by_cases h : 2 ≤ V.val.1
  · have hk : planeKineticOnly K V.val.1 V.val.2 = 0 := by
      rcases V with ⟨⟨d, w⟩, hv⟩
      cases d with
      | zero =>
        change 2 ≤ 0 at h
        omega
      | succ => rfl
    simpa only [planeWordMomentActivity, planeHighPart, h, ite_true, hk, enorm_zero, mul_zero, add_zero]
      using planeWordMomentActivity_prepared_le K b hb p hz V.val
  · simp [planeWordMomentActivity, planeHighPart, h]

/-- The prepared sextic-and-higher sector has pinned activity of
order two on a common bare interval, with the actual incoming divisor. -/
theorem secondPreparedHighPart_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      ‖planeRatio U‖ ≤ 1 / 2 →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity
        (planeHighPart (planePrepared U)) b p S.val) ≤ ENNReal.ofReal (C * |bareCoordinate a| ^ 2) := by
  have hb₂ : 1 ≤ 2 * b := by linarith
  obtain ⟨r₁, C₁, hr₁, hC₁, h₁⟩ := planeBareHighPart_pinned_support_mass_le (2 * b) hb₂ p
  obtain ⟨r₂, C₂, hr₂, hC₂, h₂⟩ := topFastHighPart_pinned_support_mass_le (2 * b) hb₂ p
  refine ⟨min r₁ r₂, C₁ + C₂, lt_min hr₁ hr₂, add_nonneg hC₁ hC₂, ?_⟩
  intro a ha U hz g
  refine (planeHighPrepared_pinned_support_mass_le U b (by linarith) p hz g).trans ?_
  have hU : planeHighPart U = planeHighPart (planeBare a) +
      planeHighPart (planeFastContribution 0 (planeBare a)) := by
    funext d w
    by_cases hd : 2 ≤ d <;> simp [U, planeHighPart, hd]
  rw [hU]
  refine (ENNReal.tsum_le_tsum fun S : {S : Finset Leg // g ∈ S} =>
    planeMomentSupportActivity_add_le (planeHighPart (planeBare a))
      (planeHighPart (planeFastContribution 0 (planeBare a))) (2 * b) p S.val).trans ?_
  rw [ENNReal.tsum_add]
  refine (add_le_add (h₁ a (ha.trans (min_le_left _ _)) g)
    (h₂ a (ha.trans (min_le_right _ _)) g)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
