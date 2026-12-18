-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionStencil
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopPlacementBudget
import Mathlib.Tactic

/-! # Uncollected inherited placements with their local projections -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

/-- Number of terms after resolving the inherited remainder. Degree two has
an original term and the five stencil terms. Degree four has an original
term and its collapsed quartic. Higher degrees keep the original word. -/
def secondRemainderTermCount : ℕ → ℕ
  | 0 => 6
  | 1 => 2
  | _ + 2 => 1

/-- Resolved point words of the inherited remainder, before field rescaling. -/
def secondRemainderTermWord :
    (d : ℕ) → (Fin (2 * (d + 1)) → Leg) → Fin (secondRemainderTermCount d) →
      (Fin (2 * (d + 1)) → Leg)
  | 0, w, j => Fin.cases w (secondStencilWord w) j
  | 1, w, j => Fin.cases w (fun _ => secondCollapsedWord w) j
  | _ + 2, w, _ => w

/-- The signed coefficients retain the negative sign of the local
projection; field rescaling is common to the whole degree. -/
noncomputable def secondRemainderTermWeight :
    (d : ℕ) → (Fin (2 * (d + 1)) → Leg) → Fin (secondRemainderTermCount d) → ℂ
  | 0, w, j => Fin.cases 1 (fun i => -secondStencilWeight w i) j
  | 1, _, j => Fin.cases 1 (fun _ => -1) j
  | _ + 2, _, _ => 1

private theorem supportMoment_one_le (S : Finset Leg) : 1 ≤ planeTopSupportMoment S :=
  le_add_of_nonneg_right Metric.diam_nonneg

private theorem secondRemainderTerm_moment_le (d : ℕ) (w : Fin (2 * (d + 1)) → Leg)
    (j : Fin (secondRemainderTermCount d)) :
    planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ≤
      2 * planeTopSupportMoment (Finset.univ.image w) := by
  have hM := supportMoment_one_le (Finset.univ.image w)
  rcases d with _ | _ | d
  · refine Fin.cases ?_ (fun i => ?_) j
    · change planeTopSupportMoment (Finset.univ.image w) ≤ _
      linarith only [hM]
    · exact (secondStencilWord_moment_le w i).trans (by linarith only [hM])
  · refine Fin.cases ?_ (fun _ => ?_) j
    · change planeTopSupportMoment (Finset.univ.image w) ≤ _
      linarith only [hM]
    · exact (secondCollapsedWord_moment_le w).trans (by linarith only [hM])
  · change planeTopSupportMoment (Finset.univ.image w) ≤ _
    linarith only [hM]

private theorem secondRemainderTerm_norm_le (d : ℕ) (w : Fin (2 * (d + 1)) → Leg)
    (j : Fin (secondRemainderTermCount d)) :
    ‖secondRemainderTermWeight d w j‖ ≤ planeTopSupportMoment (Finset.univ.image w) := by
  have hM := supportMoment_one_le (Finset.univ.image w)
  rcases d with _ | _ | d
  · refine Fin.cases ?_ (fun i => ?_) j
    · change ‖(1 : ℂ)‖ ≤ _
      simpa only [norm_one] using hM
    · change ‖-secondStencilWeight w i‖ ≤ _
      simpa only [norm_neg] using secondStencilWeight_norm_le w i
  · refine Fin.cases ?_ (fun i => ?_) j
    · change ‖(1 : ℂ)‖ ≤ _
      simpa only [norm_one] using hM
    · change ‖(-1 : ℂ)‖ ≤ _
      simpa only [norm_neg, norm_one] using hM
  · simpa only [secondRemainderTermWeight, norm_one] using hM

private theorem secondRemainderTermCount_le (d : ℕ) : secondRemainderTermCount d ≤ 6 := by
  rcases d with _ | _ | d <;> simp [secondRemainderTermCount]

/-- Resolving all local projections costs one extra moment of the original
word. Every output word is charged its own support moment in the sum. -/
theorem secondRemainderTerms_mass_le (b : ℝ) (hb : 0 ≤ b) (p d : ℕ)
    (w : Fin (2 * (d + 1)) → Leg) :
    (∑ j : Fin (secondRemainderTermCount d), ENNReal.ofReal
        (b ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p) *
          ‖secondRemainderTermWeight d w j‖ₑ) ≤
      ENNReal.ofReal (6 * 2 ^ p) * ENNReal.ofReal
        (b ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image w) ^ (p + 1)) := by
  let M := planeTopSupportMoment (Finset.univ.image w)
  let B := b ^ (2 * (d + 1))
  have hB : 0 ≤ B := pow_nonneg hb _
  have hM : 0 ≤ M := zero_le_one.trans (supportMoment_one_le _)
  let R := ENNReal.ofReal (2 ^ p * (B * M ^ (p + 1)))
  have hc (j : Fin (secondRemainderTermCount d)) :
      ENNReal.ofReal (B *
        planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p) *
          ‖secondRemainderTermWeight d w j‖ₑ ≤ R := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hB (pow_nonneg (by
      unfold planeTopSupportMoment; positivity) _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (B * (2 * M) ^ p) * M :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans (supportMoment_one_le _))
              (secondRemainderTerm_moment_le d w j) _) hB)
          (secondRemainderTerm_norm_le d w j) (norm_nonneg _)
          (mul_nonneg hB (pow_nonneg (by positivity) _))
      _ = _ := by rw [mul_pow, pow_succ]; ring
  calc
    _ ≤ ∑ _j : Fin (secondRemainderTermCount d), R := Finset.sum_le_sum fun j _ => hc j
    _ = (secondRemainderTermCount d : ℝ≥0∞) * R := by simp [nsmul_eq_mul]
    _ ≤ 6 * R := mul_le_mul' (by exact_mod_cast secondRemainderTermCount_le d) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_mul (by norm_num)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The local projections of every inherited canonical placement can be
resolved before collecting the child point coefficients. The estimate
takes the absolute value of each placement and each resolved term. -/
theorem secondInheritedRemainder_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      (∑' d : ℕ, ∑' u : TopCanonicalPlacement d,
        let w := (topContourPlacementDatum u.1.2 u.2).1.val
        ∑ j : Fin (secondRemainderTermCount d), ENNReal.ofReal
          (b ^ (2 * (d + 1)) *
            planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p) *
            ‖topPlacedCoefficient a u * secondRemainderTermWeight d w j‖ₑ) ≤
          ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, H⟩ := topPlacementMomentMass_linear b hb (p + 1)
  let c : ℝ := 6 * 2 ^ p
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨r, c * C, hr, mul_nonneg hc hC, fun a ha => ?_⟩
  calc
    _ ≤ ∑' d : ℕ, ∑' u : TopCanonicalPlacement d,
          ENNReal.ofReal c * topPlacementMomentMass a b (p + 1) d u := by
      apply ENNReal.tsum_le_tsum
      intro d
      apply ENNReal.tsum_le_tsum
      intro u
      let w := (topContourPlacementDatum u.1.2 u.2).1.val
      let m := ‖topPlacedCoefficient a u‖ₑ
      have he (j : Fin (secondRemainderTermCount d)) :
          ENNReal.ofReal (b ^ (2 * (d + 1)) *
            planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p) *
            ‖topPlacedCoefficient a u * secondRemainderTermWeight d w j‖ₑ =
          (ENNReal.ofReal (b ^ (2 * (d + 1)) *
            planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p) *
            ‖secondRemainderTermWeight d w j‖ₑ) * m := by
        simp only [enorm_mul, m]
        ac_rfl
      change (∑ j : Fin (secondRemainderTermCount d), ENNReal.ofReal
        (b ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p) *
          ‖topPlacedCoefficient a u * secondRemainderTermWeight d w j‖ₑ) ≤ _
      simp only [he, ← Finset.sum_mul]
      unfold topPlacementMomentMass
      change _ ≤ ENNReal.ofReal c * (ENNReal.ofReal
        (b ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image w) ^ (p + 1)) * m)
      rw [← mul_assoc]
      exact mul_le_mul' (secondRemainderTerms_mass_le b (zero_le_one.trans hb) p d w) le_rfl
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [mul_assoc, ENNReal.ofReal_mul hc]
      exact mul_le_mul' le_rfl (H a ha)

end TiltedIsing.Impl.Reference.GMT17Printed
