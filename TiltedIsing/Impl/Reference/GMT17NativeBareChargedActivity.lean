-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareChargedLegs
public import TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import TiltedIsing.Impl.RG.FirstTreesExternalRoot
import all TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedLegs
import Mathlib.Tactic

/-! # Rooted absolute valence mass of the bare charged terms

The degree reserve used by the site cluster estimate is retained for
the actual signed exterior words. Pinning a generator removes the
unrestricted translation sum, even for the full cyclic rows.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Positive valence mass at a fixed generator before applying the
connected insertion bound. -/
@[expose] noncomputable def rootedDegreeMass {d : ℕ} (g : Fin (2 * d)) (R : ℝ)
    (V : Algebra d) : ℝ :=
  ∑ S : Finset (Fin (2 * d)),
    if g ∈ S then ‖(monomialBasis d).coord S V‖ * R ^ S.card else 0

theorem rootedDegreeMass_nonneg {d : ℕ} (g : Fin (2 * d)) {R : ℝ} (hR : 0 ≤ R)
    (V : Algebra d) : 0 ≤ rootedDegreeMass g R V := by
  unfold rootedDegreeMass
  exact Finset.sum_nonneg fun S _ => by split_ifs <;> positivity

theorem rootedDegreeMass_sum_le {d : ℕ} (g : Fin (2 * d)) {R : ℝ} (hR : 0 ≤ R)
    {I : Type*} (s : Finset I) (V : I → Algebra d) :
    rootedDegreeMass g R (∑ i ∈ s, V i) ≤ ∑ i ∈ s, rootedDegreeMass g R (V i) := by
  classical
  unfold rootedDegreeMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun U _ => ?_
  by_cases hU : g ∈ U
  · simp only [hU, ite_true, map_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR _)
  · simp [hU]

theorem rootedDegreeMass_smul {d : ℕ} (g : Fin (2 * d)) (R : ℝ) (a : ℂ) (V : Algebra d) :
    rootedDegreeMass g R (a • V) = ‖a‖ * rootedDegreeMass g R V := by
  simp [rootedDegreeMass, Finset.mul_sum, map_smul, mul_assoc, mul_ite]

/-- Uniform-in-period bound for an actual lifted bare word summed over
translations, with one output generator pinned. The number of choices
of the root occurrence is its exterior degree (t). -/
theorem chargedBareWord_rootedDegreeMass_le (n : ℕ) {t : ℕ} (ht : 0 < t)
    (f : Fin t → Position) (g : Fin (2 * (2 * pairCount n))) {R : ℝ} (hR : 1 ≤ R) :
    (∑ x : Site n, rootedDegreeMass g R
      (ExteriorAlgebra.ιMulti ℂ t (fun i => chargedBareLeg n (liftSite x + f i)))) ≤
      (t : ℝ) * (8 * R) ^ t := by
  classical
  let e (x : Site n) (i : Fin t) := chargedBareLeg n (liftSite x + f i)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hword (x : Site n) :
      rootedDegreeMass g R (ExteriorAlgebra.ιMulti ℂ t (e x)) ≤
        (R ^ t * 8 ^ (t - 1)) * ∑ i : Fin t, ‖e x i g‖ := by
    have h := firstTreeExternalWord_rooted_bound (e x) g (fun U => R ^ U.card)
      (fun _ => pow_nonneg hR₀ _) (fun _ _ => 1) (fun _ _ => zero_le_one)
      (R ^ t) (pow_nonneg hR₀ _) (fun a => by
        simp only [Finset.prod_const_one, mul_one]
        exact pow_le_pow_right₀ hR (Finset.card_image_le.trans_eq (by simp)))
    simp only [rootedDegreeMass, mul_one] at h ⊢
    refine h.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR₀ _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (8 ^ (t - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hp := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin t)).erase i)
      (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun j _ => chargedBareLeg_sum_norm_le n (liftSite x + f j))
    simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] using hp
  calc
    _ ≤ ∑ x : Site n, (R ^ t * 8 ^ (t - 1)) * ∑ i : Fin t, ‖e x i g‖ :=
      Finset.sum_le_sum fun x _ => hword x
    _ = (R ^ t * 8 ^ (t - 1)) * ∑ i : Fin t, ∑ x : Site n, ‖e x i g‖ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R ^ t * 8 ^ (t - 1)) * ∑ _i : Fin t, (8 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => chargedBareLeg_pinned_sum_norm_le n (f i) g) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      have he : (8 : ℝ) ^ (t - 1) * 8 = 8 ^ t := by
        rw [← pow_succ, Nat.sub_add_cancel ht]
      calc
        _ = (t : ℝ) * ((8 ^ (t - 1) * 8) * R ^ t) := by ring
        _ = _ := by rw [he]

private theorem nativeChargedInput_map_word (n : ℕ) {t : ℕ} (x : Fin t → Position) :
    nativeChargedInput n (ExteriorAlgebra.ιMulti ℂ t (fun i => siteVector n (x i))) =
      ExteriorAlgebra.ιMulti ℂ t (fun i => chargedBareLeg n (x i)) := by
  unfold nativeChargedInput
  rw [ExteriorAlgebra.map_apply_ιMulti]
  rfl

/-- Rooted degree mass of the sum of the actual contours of one length
and orientation, retaining the finite-row activity and placement rule. -/
theorem chargedContour_rootedDegreeMass_le (n : ℕ) (v : ℝ) (dir : Bool) {k : ℕ} (hk : 0 < k)
    (g : Fin (2 * (2 * pairCount n))) {R : ℝ} (hR : 1 ≤ R) :
    rootedDegreeMass g R (nativeChargedInput n
      (∑ x : Site n, if countContour dir k x then contourVertex n v dir k (liftSite x) else 0)) ≤
      ‖contourActivity n k (plaquetteActivity v)‖ * (2 * (k : ℝ)) * (8 * R) ^ (2 * k) := by
  classical
  let w (x : Site n) := ExteriorAlgebra.ιMulti ℂ (2 * k)
    (fun i => chargedBareLeg n (liftSite x + contourOffset dir k i))
  let a := contourActivity n k (plaquetteActivity v)
  have ha : 0 ≤ ‖a‖ := norm_nonneg a
  rw [map_sum]
  refine (rootedDegreeMass_sum_le g (zero_le_one.trans hR) _ _).trans ?_
  calc
    _ ≤ ∑ x : Site n, ‖a‖ * rootedDegreeMass g R (w x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · unfold contourVertex
        rw [map_smul, rootedDegreeMass_smul, nativeChargedInput_map_word]
        have hdir : ‖bondPrefactor dir‖ = 1 := by cases dir <;> simp [bondPrefactor]
        simp only [norm_mul, norm_pow, hdir, one_pow, norm_neg, norm_one, one_mul, mul_one]
        rfl
      · have hzero : rootedDegreeMass g R (nativeChargedInput n 0) = 0 := by
          simp [rootedDegreeMass]
        rw [hzero]
        exact mul_nonneg ha (rootedDegreeMass_nonneg g (zero_le_one.trans hR) _)
    _ = ‖a‖ * ∑ x : Site n, rootedDegreeMass g R (w x) := (Finset.mul_sum ..).symm
    _ ≤ ‖a‖ * ((2 * k : ℕ) : ℝ) * (8 * R) ^ (2 * k) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (chargedBareWord_rootedDegreeMass_le n (by omega) (contourOffset dir k) g hR) ha
    _ = _ := by simp [a, Nat.cast_mul]

end TiltedIsing.Impl.Reference.GMT17Native
