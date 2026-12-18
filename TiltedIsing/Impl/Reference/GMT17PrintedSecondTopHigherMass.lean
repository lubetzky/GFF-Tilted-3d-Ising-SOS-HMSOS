-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopKernelMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopKernelMass
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import Mathlib.Tactic

/-! # Quadratic reserve in every fast output of degree at least four

The sign and covariance are fixed in each top-shell Wick datum.
All dependence on the bare coordinate factors out as an integer power.
At degree four or higher, the only potentially linear insertion
either has no fast legs or has too few slots.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

private theorem topHigherBarePower_ge_two {s d : ℕ} (hd : 1 ≤ d)
    {w : Fin (2 * (d + 1)) → Leg} {D : PlaneWickDatum (s + 1) d}
    (h : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0) :
    2 ≤ planeWickBarePower D := by
  by_cases h₁ : d = 1
  · subst d
    exact planeWickBarePower_quartic_ge_two_of_nonzero h
  · by_contra! h₂
    have hs := planeWickBarePower_ge_of_nonzero h
    obtain ⟨hs₀, hdeg⟩ := planeWickBarePower_one_of_nonzero h (by omega)
    subst s
    have hcount := Fintype.card_le_of_injective D.external D.external.injective
    rw [Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_fin, hdeg] at hcount
    omega

private theorem topReservedMass_factor (a b : ℝ) (p s d : ℕ)
    (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d) :
    topReservedMass a b p s d (w, D) =
      ENNReal.ofReal (|bareCoordinate a| ^ planeWickBarePower D) *
        (ENNReal.ofReal (b ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val)) ^ p) *
        ENNReal.ofReal ‖((s + 1).factorial : ℂ)⁻¹ *
          planeWickTerm (planeCovariance 0 0) planeBareUnit w.val D‖) := by
  simp only [topReservedMass, planeTopWeightedWickDatum, one_mul, planeTopWickTerm_factor]
  rw [mul_left_comm (((s + 1).factorial : ℂ)⁻¹), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ENNReal.ofReal_mul (pow_nonneg (abs_nonneg (bareCoordinate a)) _)]
  ac_rfl

private theorem topHigherReservedMass_le (a a₀ b : ℝ) (p s d : ℕ) (hd : 1 ≤ d)
    (h₀ : 0 < bareCoordinate a₀) (ha : |bareCoordinate a| ≤ bareCoordinate a₀)
    (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d) :
    topReservedMass a b p s d (w, D) ≤
      ENNReal.ofReal ((|bareCoordinate a| / bareCoordinate a₀) ^ 2) *
        topReservedMass a₀ b p s d (w, D) := by
  rw [topReservedMass_factor, topReservedMass_factor, abs_of_pos h₀]
  by_cases h : planeWickTerm (planeCovariance 0 0) planeBareUnit w.val D = 0
  · simp [h]
  · let k := planeWickBarePower D
    let v := |bareCoordinate a|
    let r := bareCoordinate a₀
    have ht : v / r ≤ 1 := (div_le_one h₀).mpr ha
    have hpow : v ^ k ≤ (v / r) ^ 2 * r ^ k := by
      have hr : (v / r) * r = v := div_mul_cancel₀ _ h₀.ne'
      calc
        _ = (v / r) ^ k * r ^ k := by rw [← mul_pow, hr]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (div_nonneg (abs_nonneg _) h₀.le) ht
            (topHigherBarePower_ge_two hd h)) (pow_nonneg h₀.le _)
    let W := ENNReal.ofReal (b ^ (2 * (d + 1)) *
        planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val)) ^ p) *
      ENNReal.ofReal ‖((s + 1).factorial : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) planeBareUnit w.val D‖
    change ENNReal.ofReal (v ^ k) * W ≤
      ENNReal.ofReal ((v / r) ^ 2) * (ENNReal.ofReal (r ^ k) * W)
    rw [← mul_assoc (ENNReal.ofReal ((v / r) ^ 2)),
      ← ENNReal.ofReal_mul (sq_nonneg (v / r))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl

/-- At degrees four and above, the actual fast top successor has
quadratic rooted support mass, with all higher degrees controlled by
one common field reserve and all insertion counts summed. -/
theorem topFastKernel_higher_weighted_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      (∑' d : {d : ℕ // 1 ≤ d}, ∑' w : RootedTopWord d.val,
        ENNReal.ofReal (b ^ (2 * (d.val + 1)) *
          planeTopSupportMoment (Finset.univ.image w.val) ^ p) *
          ‖planeFastContribution 0 (planeBare a) d.val w.val‖ₑ) ≤
        ENNReal.ofReal (C * |bareCoordinate a| ^ 2) := by
  obtain ⟨r₁, B, hr₁, hB, H⟩ := topReservedMass_le b hb p
  let r := min r₁ 1
  have hr : 0 < r := lt_min hr₁ one_pos
  let a₀ := plaquetteParameter r
  have h₀ : bareCoordinate a₀ = r :=
    bareCoordinate_plaquetteParameter ((min_le_right r₁ (1 : ℝ)).trans_lt (by norm_num))
  have ha₀ : |bareCoordinate a₀| ≤ r₁ := by
    rw [h₀, abs_of_pos hr]
    exact min_le_left _ _
  refine ⟨r, 2 * B / r, hr, by positivity, fun a ha => ?_⟩
  let W (a : ℝ) (d : ℕ) := ∑' s : ℕ, ∑' i, topReservedMass a b p s d i
  have hW (d : ℕ) :
      (∑' w : RootedTopWord d, ENNReal.ofReal (b ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.image w.val) ^ p) *
          ‖planeFastContribution 0 (planeBare a) d w.val‖ₑ) ≤ W a d := by
    refine (ENNReal.tsum_le_tsum (topFastCoefficient_weighted_le a b hb p d)).trans_eq ?_
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun s => ENNReal.tsum_prod'.symm
  have hcomp (d : {d : ℕ // 1 ≤ d}) :
      W a d.val ≤ ENNReal.ofReal ((|bareCoordinate a| / r) ^ 2) * W a₀ d.val := by
    unfold W
    simp only [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro s
    apply ENNReal.tsum_le_tsum
    rintro ⟨w, D⟩
    rw [← h₀]
    exact topHigherReservedMass_le a a₀ b p s d.val d.property (h₀.symm ▸ hr) (h₀.symm ▸ ha) w D
  calc
    _ ≤ ∑' d : {d : ℕ // 1 ≤ d}, W a d.val :=
      ENNReal.tsum_le_tsum fun d => hW d.val
    _ ≤ ENNReal.ofReal ((|bareCoordinate a| / r) ^ 2) *
        ∑' d : {d : ℕ // 1 ≤ d}, W a₀ d.val := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum hcomp
    _ ≤ ENNReal.ofReal ((|bareCoordinate a| / r) ^ 2) *
        ENNReal.ofReal (2 * B * |bareCoordinate a₀|) :=
      mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (W a₀)).trans (H a₀ ha₀))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), h₀, abs_of_pos hr]
      congr 1
      field_simp [hr.ne']

end TiltedIsing.Impl.Reference.GMT17Printed
