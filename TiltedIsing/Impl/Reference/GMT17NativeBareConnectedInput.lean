-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
public import TiltedIsing.Impl.Reference.GMT17NativeBareValence
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
import Mathlib.Tactic

/-! # A period-independent rooted input bound for the native top step

The plaquette contributes linearly. The higher contours, including
the physical winding activity, are dominated by a polynomial times
a geometric sequence after paying for the chosen valence reserve.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann

private theorem rootedDegreeMass_add_le {d : ℕ} (g : Fin (2 * d)) {R : ℝ} (hR : 0 ≤ R)
    (X Y : Algebra d) :
    rootedDegreeMass g R (X + Y) ≤ rootedDegreeMass g R X + rootedDegreeMass g R Y := by
  classical
  unfold rootedDegreeMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun U _ => ?_
  by_cases h : g ∈ U
  · simp only [h, ite_true, map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg hR _)
  · simp [h]

private theorem contour_budget_geom (n k : ℕ) (v R : ℝ) (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hv : |v| * (2 * R) ^ 2 ≤ 1) :
    ‖contourActivity n k (plaquetteActivity v)‖ * (2 * (k : ℝ)) * (8 * R) ^ (2 * k) ≤
      (128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k) * ((2 * R) ^ 4 * |v|) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have ha : ‖plaquetteActivity v‖ = (1 / 32 : ℝ) * |v| := by
    simp [plaquetteActivity, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv,
      mul_comm]
  have hv₁ : |v| ≤ 1 := (le_mul_of_one_le_right (abs_nonneg v)
    (one_le_pow₀ (by linarith))).trans hv
  have ha₁ : ‖plaquetteActivity v‖ ≤ 1 := by rw [ha]; linarith
  have hp : (16 : ℝ) ^ k * (1 / 32 : ℝ) ^ (k - 1) = 32 * (1 / 2 : ℝ) ^ k := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, pow_succ (16 : ℝ), pow_succ (1 / 2 : ℝ)]
    calc
      _ = 16 * ((16 : ℝ) ^ t * (1 / 32 : ℝ) ^ t) := by ring
      _ = _ := by rw [← mul_pow]; norm_num; ring
  have hpow : (8 * R) ^ (2 * k) = (16 : ℝ) ^ k * (2 * R) ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    congr 1
    ring
  calc
    _ ≤ (((k : ℝ) + 1) * ‖plaquetteActivity v‖ ^ (k - 1)) *
        (2 * (k : ℝ)) * (8 * R) ^ (2 * k) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_contourActivity_le n k _ (by omega) ha₁)
          (by positivity)) (by positivity)
    _ = (64 * (k : ℝ) * ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) *
        (|v| ^ (k - 1) * (2 * R) ^ (2 * k)) := by
      rw [ha, mul_pow, hpow]
      calc
        _ = (16 ^ k * (1 / 32 : ℝ) ^ (k - 1)) *
            (2 * (k : ℝ) * ((k : ℝ) + 1)) * (|v| ^ (k - 1) * (2 * R) ^ (2 * k)) := by ring
        _ = _ := by rw [hp]; ring
    _ ≤ (128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k) *
        ((2 * R) ^ 4 * |v|) := by
      apply mul_le_mul _ (activity_pow_mul_valence_le hk (abs_nonneg v) (by positivity) hv)
        (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hK : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
      calc
        _ ≤ 64 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity)
        _ = 64 * ((k : ℝ) + 1) ^ 3 := by ring
        _ ≤ _ := by gcongr; norm_num

/-- The actual bare action, duplicated into the determinant site
algebra, has a rooted valence bound linear in the coupling with radius
chosen before the torus size and root. -/
theorem nativeCharged_bare_rootedDegreeMass_bound {R : ℝ} (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (v : ℝ), |v| * (2 * R) ^ 2 ≤ 1 →
      ∀ g : Fin (2 * (2 * pairCount n)),
        rootedDegreeMass g R (nativeChargedInput n (barePotential n v)) ≤ B * |v| := by
  classical
  let D (k : ℕ) := 128 * ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k
  let B := ((8 * R) ^ 4 / 4) + 2 * (∑' k, D k) * (2 * R) ^ 4
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hD (k : ℕ) : 0 ≤ D k := by dsimp [D]; positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (by norm_num) (tsum_nonneg hD)) (by positivity))
  refine ⟨B, hB, ?_⟩
  intro n v hv g
  let P := (2 * plaquetteActivity v) • (∑ x : Site n, plaquetteVertex n (liftSite x))
  have hP : rootedDegreeMass g R (nativeChargedInput n P) ≤ ((8 * R) ^ 4 / 4) * |v| := by
    have h := chargedBareWord_rootedDegreeMass_le n (by decide : 0 < 4) plaquetteOffset g hR
    dsimp only [P]
    rw [map_smul, rootedDegreeMass_smul, map_sum]
    simp only [plaquetteVertex, nativeChargedInput_map_word]
    have hmass := (rootedDegreeMass_sum_le g hR₀
      (Finset.univ : Finset (Site n)) _).trans h
    refine (mul_le_mul_of_nonneg_left hmass (norm_nonneg ((2 : ℂ) * plaquetteActivity v))).trans_eq ?_
    rw [norm_mul]
    norm_num [plaquetteActivity, norm_div, Complex.norm_real, Real.norm_eq_abs] <;> ring
  have hH : rootedDegreeMass g R (nativeChargedInput n (bareHigher n v)) ≤
      (2 * (∑' k, D k) * (2 * R) ^ 4) * |v| := by
    unfold bareHigher
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site n))), map_sum]
    refine (rootedDegreeMass_sum_le g hR₀ _ _).trans ?_
    have hm (dir : Bool) :
        rootedDegreeMass g R (∑ k ∈ Finset.Icc 3 (side n), ∑ x : Site n,
          nativeChargedInput n (if countContour dir k x then contourVertex n v dir k (liftSite x)
            else 0)) ≤
          (∑' k, D k) * ((2 * R) ^ 4 * |v|) := by
      refine (rootedDegreeMass_sum_le g hR₀ _ _).trans ?_
      calc
        _ ≤ ∑ k ∈ Finset.Icc 3 (side n), D k * ((2 * R) ^ 4 * |v|) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [← map_sum]
          have hk' := (Finset.mem_Icc.mp hk).1
          exact (chargedContour_rootedDegreeMass_le n v dir (by omega) g hR).trans
            (contour_budget_geom n k v R (by omega) hR hv)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (bareContourAnchoredMoment_majorant_summable.sum_le_tsum _
            (fun k _ => hD k)) (by positivity)
    calc
      _ ≤ ∑ _dir : Bool, (∑' k, D k) * ((2 * R) ^ 4 * |v|) := Finset.sum_le_sum fun dir _ => hm dir
      _ = _ := by simp; ring
  rw [barePotential, map_add]
  exact (rootedDegreeMass_add_le g hR₀ _ _).trans
    ((add_le_add hP hH).trans_eq (by dsimp [B]; ring))

end TiltedIsing.Impl.Reference.GMT17Native
