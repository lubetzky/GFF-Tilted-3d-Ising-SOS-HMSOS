-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeRootedTransport
import TiltedIsing.Impl.RG.FirstTreesExternalRoot
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Rooted mass for short exterior words

Each leg is supported at a fixed point. One occurrence absorbs the
anchor and every other occurrence uses its full absolute column mass.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Rooted spatial mass of a word whose legs are supported at positions
of pairwise distance at most `D`. -/
theorem rootedSpatialMass_word_le {d t : ℕ} {X : Type*} [PseudoMetricSpace X]
    (p : Fin (2 * d) → X) (g : Fin (2 * d)) (e : Fin t → GeneratorSpace d)
    (x : Fin t → X) {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hx : ∀ i j, dist (x i) (x j) ≤ D)
    (hs : ∀ i j, e i j ≠ 0 → p j = x i) :
    rootedSpatialMass p g R (ExteriorAlgebra.ιMulti ℂ t e) ≤
      (R ^ t * (1 + D)) * ∑ i : Fin t, ‖e i g‖ *
        ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ := by
  classical
  let W (S : Finset (Fin (2 * d))) := if g ∈ S then R ^ S.card * supportDiameterWeight p S else 0
  have hW (S : Finset (Fin (2 * d))) : 0 ≤ W S := by
    unfold W
    split_ifs
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (supportDiameterWeight_nonneg _ _)
    · exact le_rfl
  let A := R ^ t * (1 + D)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h := firstTreeExternalWord_weighted_bound e W hW
  simp only [W, mul_ite, mul_zero] at h
  unfold rootedSpatialMass
  refine h.trans ?_
  have hterm (f : Fin t → Fin (2 * d)) :
      (if g ∈ Finset.univ.image f then
        (∏ i, ‖e i (f i)‖) * (R ^ (Finset.univ.image f).card *
          supportDiameterWeight p (Finset.univ.image f)) else 0) ≤
      A * (if g ∈ Finset.univ.image f then ∏ i, ‖e i (f i)‖ else 0) := by
    split_ifs with hg
    · by_cases hf : ∀ i, e i (f i) ≠ 0
      · have hd : supportDiameterWeight p (Finset.univ.image f) ≤ 1 + D := by
          unfold supportDiameterWeight
          apply add_le_add_right
          apply Metric.diam_le_of_forall_dist_le hD
          intro y hy z hz
          rw [Finset.image_image] at hy hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
          simpa only [Function.comp_apply, hs _ _ (hf _)] using hx i j
        rw [mul_comm A]
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        exact mul_le_mul (pow_le_pow_right₀ hR (Finset.card_image_le.trans_eq (by simp))) hd
          (supportDiameterWeight_nonneg _ _) (pow_nonneg (zero_le_one.trans hR) _)
      · push Not at hf
        obtain ⟨i, hi⟩ := hf
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul, mul_zero]
    · simp
  calc
    _ ≤ ∑ f : Fin t → Fin (2 * d), A *
        (if g ∈ Finset.univ.image f then ∏ i, ‖e i (f i)‖ else 0) :=
      Finset.sum_le_sum fun f _ => hterm f
    _ = A * ∑ f : Fin t → Fin (2 * d), if g ∈ Finset.univ.image f then
        ∏ i, ‖e i (f i)‖ else 0 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstTreeRootedProductSum_le (fun i y => ‖e i y‖) (fun _ _ => norm_nonneg _) g) hA

end TiltedIsing.Impl.Reference.GMT17Native
