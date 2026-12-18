-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorFarQuadrature
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Uniform smallness of the theta correction at singular characters -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set
open scoped Topology

noncomputable section

/-- The half-character coordinates in KSW (3), using principal arguments. -/
def freeSectorThetaArgument (z : Circle) : ℝ :=
  Complex.arg (-(z : ℂ)) / (2 * Real.pi)

/-- The single-node correction in KSW Theorem 1, (3) and (9). -/
def freeSectorThetaCorrection (z : Circle × Circle) (τ : ℂ) : ℝ :=
  let a := freeSectorThetaArgument z.1
  let b := freeSectorThetaArgument z.2
  ‖jacobiTheta₂ ((a : ℂ) * τ - (b : ℂ)) τ *
    Complex.exp (Real.pi * Complex.I * τ * (a : ℂ) ^ 2) / ModularForm.eta τ‖

private theorem freeSectorThetaArgument_mem (z : Circle) :
    freeSectorThetaArgument z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  unfold freeSectorThetaArgument
  apply mem_Icc.mpr
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [Complex.neg_pi_lt_arg (-(z : ℂ))]
  · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [Complex.arg_le_pi (-(z : ℂ))]

private theorem freeSectorThetaArgument_near_half (z : Circle) :
    ∃ a : ℝ, (a = 1 / 2 ∨ a = -(1 / 2)) ∧
      |freeSectorThetaArgument z - a| ≤ dist z 1 / 4 := by
  have harg : |Complex.arg (z : ℂ)| ≤ (Real.pi / 2) * dist z 1 := by
    simpa only [div_one] using freeSector_circle_arg_div_le z 1
  have he : Complex.arg (-(z : ℂ)) = Complex.arg (z : ℂ) + Real.pi ∨
      Complex.arg (-(z : ℂ)) = Complex.arg (z : ℂ) - Real.pi := by
    rcases lt_trichotomy (z : ℂ).im 0 with h | h | h
    · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_of_im_neg h)
    · have hr : (z : ℂ).re ≠ 0 := by
        intro hz
        apply z.coe_ne_zero
        exact Complex.ext hz h
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact Or.inr (Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inr ⟨h, hr⟩))
      · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨h, hr⟩))
    · exact Or.inr (Complex.arg_neg_eq_arg_sub_pi_of_im_pos h)
  have hnorm : |Complex.arg (z : ℂ) / (2 * Real.pi)| ≤ dist z 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    exact harg.trans_eq (by ring)
  rcases he with h | h
  · refine ⟨1 / 2, Or.inl rfl, ?_⟩
    convert hnorm using 2
    rw [freeSectorThetaArgument, h]
    field_simp [Real.pi_ne_zero]
    ring
  · refine ⟨-(1 / 2), Or.inr rfl, ?_⟩
    convert hnorm using 2
    rw [freeSectorThetaArgument, h]
    field_simp [Real.pi_ne_zero]
    ring

private theorem jacobiTheta₂_half_sum_zero (τ : ℂ) :
    jacobiTheta₂ ((τ + 1) / 2) τ = 0 := by
  let z := (τ + 1) / 2
  have h₁ : -z + τ + 1 = z := by dsimp [z]; ring
  have h₂ : - (Real.pi : ℂ) * Complex.I * (τ + 2 * -z) =
      (Real.pi : ℂ) * Complex.I := by dsimp [z]; ring
  have he : jacobiTheta₂ z τ = -jacobiTheta₂ z τ := by
    calc
      _ = jacobiTheta₂ (-z + τ + 1) τ := by rw [h₁]
      _ = jacobiTheta₂ (-z + τ) τ := jacobiTheta₂_add_left _ _
      _ = _ := by
        rw [jacobiTheta₂_add_left', h₂, Complex.exp_pi_mul_I, jacobiTheta₂_neg_left, neg_one_mul]
  linear_combination he / 2

private theorem jacobiTheta₂_half_sub_zero (τ : ℂ) :
    jacobiTheta₂ ((τ - 1) / 2) τ = 0 := by
  rw [← jacobiTheta₂_add_left ((τ - 1) / 2) τ, show (τ - 1) / 2 + 1 = (τ + 1) / 2 by ring]
  exact jacobiTheta₂_half_sum_zero τ

private theorem jacobiTheta₂_half_corners (τ : ℂ) {a b : ℝ}
    (ha : a = 1 / 2 ∨ a = -(1 / 2)) (hb : b = 1 / 2 ∨ b = -(1 / 2)) :
    jacobiTheta₂ ((a : ℂ) * τ - (b : ℂ)) τ = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> push_cast
  · rw [show (1 / 2 : ℂ) * τ - 1 / 2 = (τ - 1) / 2 by ring]
    exact jacobiTheta₂_half_sub_zero τ
  · rw [show (1 / 2 : ℂ) * τ - -(1 / 2) = (τ + 1) / 2 by ring]
    exact jacobiTheta₂_half_sum_zero τ
  · rw [show -(1 / 2 : ℂ) * τ - 1 / 2 = -((τ + 1) / 2) by ring, jacobiTheta₂_neg_left]
    exact jacobiTheta₂_half_sum_zero τ
  · rw [show -(1 / 2 : ℂ) * τ - -(1 / 2) = -((τ - 1) / 2) by ring, jacobiTheta₂_neg_left]
    exact jacobiTheta₂_half_sub_zero τ

private theorem theta_argument_norm_le (τ : ℂ) {a b : ℝ}
    (ha : a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) (hb : b ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ‖(a : ℂ) * τ - (b : ℂ)‖ ≤ (‖τ‖ + 1) / 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ (1 / 2 : ℝ) * ‖τ‖ + 1 / 2 := add_le_add
      (mul_le_mul_of_nonneg_right (abs_le.mpr ha) (norm_nonneg _)) (abs_le.mpr hb)
    _ = _ := by ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. On any compact conformal-shape
set in the upper half-plane, the single-node theta correction is bounded by
one uniform constant times the relative character's distance to the identity.
The correction vanishes at the identity and is estimated from either side
of the argument cut. -/
theorem freeSectorThetaCorrection_le (K : Set ℂ) (hK : IsCompact K)
    (hupper : ∀ τ ∈ K, 0 < τ.im) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ K, ∀ z : Circle × Circle,
      freeSectorThetaCorrection z τ ≤ C * dist z 1 := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let D := max 1 A + 1
  let B := Metric.closedBall (0 : ℂ) D
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hτD (τ : ℂ) (hτ : τ ∈ K) : ‖τ‖ + 1 ≤ D :=
    add_le_add (le_trans (hA τ hτ) (le_max_right 1 A)) le_rfl
  have hB : IsCompact B := isCompact_closedBall _ _
  have hcont : ContinuousOn (fun p : ℂ × ℂ => jacobiTheta₂' p.1 p.2) (B ×ˢ K) := by
    intro p hp
    exact (continuousAt_jacobiTheta₂' p.1 (hupper p.2 hp.2)).continuousWithinAt
  obtain ⟨M, hM⟩ := (hB.prod hK).exists_bound_of_continuousOn hcont
  let G := fun p : ℝ × ℂ =>
    Complex.exp (Real.pi * Complex.I * p.2 * (p.1 : ℂ) ^ 2) / ModularForm.eta p.2
  have hG : ContinuousOn G (J ×ˢ K) := by
    intro p hp
    have he := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (hupper p.2 hp.2)
    have hn := ModularForm.eta_ne_zero (hupper p.2 hp.2)
    apply ContinuousAt.continuousWithinAt
    exact (by fun_prop : ContinuousAt (fun p : ℝ × ℂ =>
      Complex.exp (Real.pi * Complex.I * p.2 * (p.1 : ℂ) ^ 2)) p).div
      (he.continuousAt.comp continuousAt_snd) hn
  obtain ⟨E, hE⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hG
  let M₀ := max 1 M
  let E₀ := max 1 E
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hE₀ : 0 < E₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M₀ * (D / 4) * E₀, by positivity, fun τ hτ z => ?_⟩
  let a := freeSectorThetaArgument z.1
  let b := freeSectorThetaArgument z.2
  obtain ⟨a₀, ha₀, ha⟩ := freeSectorThetaArgument_near_half z.1
  obtain ⟨b₀, hb₀, hb⟩ := freeSectorThetaArgument_near_half z.2
  let u := (a : ℂ) * τ - (b : ℂ)
  let u₀ := (a₀ : ℂ) * τ - (b₀ : ℂ)
  have hhalf (x : ℝ) (hx : x = 1 / 2 ∨ x = -(1 / 2)) : x ∈ J := by
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hmem {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : (x : ℂ) * τ - (y : ℂ) ∈ B := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (theta_argument_norm_le τ hx hy).trans (by linarith [hτD τ hτ])
  have hu := hmem (freeSectorThetaArgument_mem z.1) (freeSectorThetaArgument_mem z.2)
  have hu₀ := hmem (hhalf _ ha₀) (hhalf _ hb₀)
  have hnorm₀ : jacobiTheta₂ u₀ τ = 0 := jacobiTheta₂_half_corners τ ha₀ hb₀
  have hθ : ‖jacobiTheta₂ u τ‖ ≤ M₀ * ‖u - u₀‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v : ℂ => jacobiTheta₂ v τ) (f' := fun v : ℂ => jacobiTheta₂' v τ)
      (fun v _ => (hasDerivAt_jacobiTheta₂_fst v (hupper τ hτ)).hasDerivWithinAt)
      (fun v (hv : v ∈ B) => (hM (v, τ) ⟨hv, hτ⟩).trans (le_max_right 1 M))
      (convex_closedBall (0 : ℂ) D) hu₀ hu
    rwa [hnorm₀, sub_zero] at h
  have hab (x : Circle × Circle) :
      dist x.1 1 ≤ dist x 1 ∧ dist x.2 1 ≤ dist x 1 := by
    rw [Prod.dist_eq]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hdist : ‖u - u₀‖ ≤ (D / 4) * dist z 1 := by
    have he : u - u₀ = ((a - a₀ : ℝ) : ℂ) * τ - ((b - b₀ : ℝ) : ℂ) := by
      dsimp [u, u₀]
      push_cast
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hal := ha.trans (div_le_div_of_nonneg_right (hab z).1 (by norm_num))
    have hbl := hb.trans (div_le_div_of_nonneg_right (hab z).2 (by norm_num))
    calc
      _ ≤ dist z 1 / 4 * ‖τ‖ + dist z 1 / 4 :=
        add_le_add (mul_le_mul_of_nonneg_right hal (norm_nonneg _)) hbl
      _ = (‖τ‖ + 1) * (dist z 1 / 4) := by ring
      _ ≤ D * (dist z 1 / 4) := mul_le_mul_of_nonneg_right (hτD τ hτ) (by positivity)
      _ = _ := by ring
  have hG' : ‖G (a, τ)‖ ≤ E₀ :=
    (hE (a, τ) ⟨freeSectorThetaArgument_mem z.1, hτ⟩).trans (le_max_right 1 E)
  change ‖jacobiTheta₂ u τ * Complex.exp _ / ModularForm.eta τ‖ ≤ _
  rw [mul_div_assoc, norm_mul]
  change ‖jacobiTheta₂ u τ‖ * ‖G (a, τ)‖ ≤ _
  calc
    _ ≤ (M₀ * ((D / 4) * dist z 1)) * E₀ := mul_le_mul
      (hθ.trans (mul_le_mul_of_nonneg_left hdist hM₀.le)) hG' (norm_nonneg _) (by positivity)
    _ = _ := by ring

end

end TiltedIsing.Impl.RG

end
