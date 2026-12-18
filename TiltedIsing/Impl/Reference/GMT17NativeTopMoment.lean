-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareSpatial
public import TiltedIsing.Impl.Reference.GMT17NativeTopVacuum
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialLog
import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import Mathlib.Tactic

/-! # Pinned order majorant for the native top connected coefficients

The first diameter moment of the physical bare activity persists in the
connected expansion. The bound is on the charged coefficients whose signed
projection is the actual native output in (6.52).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster
open scoped ENNReal InnerProductSpace

private theorem pinned_activity_with_moment {γ R lam : ℝ}
    (hR : R = (lam + max 1 γ) * Real.exp 1) (hlam : 1 ≤ lam) (n : ℕ) (W : Algebra (2 * pairCount n))
    (g : Fin (2 * (2 * pairCount n))) {δ : ℝ}
    (hδ : (∑ S : Finset (Fin (2 * (2 * pairCount n))),
      ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S W‖ *
        R ^ S.card else 0) * nativeSupportMoment n S) ≤ ENNReal.ofReal δ) :
    (∑' S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr W S.1‖ *
        (lam + max 1 γ) ^ S.1.card) * nativeSupportMoment n S.1 *
          rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤ ENNReal.ofReal δ := by
  classical
  let f (S : Finset (Fin (2 * (2 * pairCount n)))) :=
    ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).coord S W‖ * R ^ S.card) *
      nativeSupportMoment n S
  have heq (S : Finset (Fin (2 * (2 * pairCount n)))) :
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr W S‖ *
        (lam + max 1 γ) ^ S.card) * nativeSupportMoment n S *
          rootedTreeExpWeight (ENNReal.ofReal 1) S = f S := by
    have he : Real.exp (S.card : ℝ) = (Real.exp 1) ^ S.card := by
      simpa only [mul_one] using Real.exp_nat_mul 1 S.card
    have hl : 0 ≤ lam + max 1 γ := by linarith [le_max_left (1 : ℝ) γ]
    rw [firstTreeExpWeight_ofReal 1 zero_le_one, one_mul, he, mul_right_comm,
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (pow_nonneg hl _))]
    simp only [f, hR, mul_pow, Module.Basis.coord_apply, mul_assoc]
  simp_rw [heq, tsum_fintype]
  rw [← Finset.sum_subtype (p := fun S => g ∈ S) (s := Finset.univ.filter (fun S => g ∈ S))
    (by simp) f, Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun S _ => ?_) hδ
  by_cases hg : g ∈ S <;> simp [hg, f]

private theorem pinned_siteLog_order_moment_le (n r : ℕ)
    (C : Matrix (Fin (2 * pairCount n)) (Fin (2 * pairCount n)) ℂ)
    (u v : Fin (2 * pairCount n) → CorrectGramSpace)
    (hgram : ∀ s t, C s t = ⟪u s, v t⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (W : Algebra (2 * pairCount n))
    (hWeven : ∀ U, (monomialBasis (2 * pairCount n)).repr W U ≠ 0 → Even U.card)
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞}
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * nativeEdgeMoment n g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr W S.1‖ *
        (lam + max 1 γ) ^ S.1.card) * nativeSupportMoment n S.1 *
          rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤ δ)
    (g : Fin (2 * (2 * pairCount n))) :
    (∑ S : Finset (Fin (2 * (2 * pairCount n))),
      ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S
        (siteLogCoefficient C W (r + 1))‖ * lam ^ S.card else 0) * nativeSupportMoment n S) ≤
      δ * (4 * (G * δ)) ^ r := by
  classical
  have h := pinned_coord_cumulant_spatial_le C u v hgram hu hv W hWeven r
    (nativeSupportMoment n) (nativeEdgeMoment n)
    (fun _ _ _ h => nativeSupportMoment_mono n h) (nativeSupportMoment_glue n r)
    hlam zero_lt_one hrow hδ g
  let Q := gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub (2 * pairCount n) W)
  let b := monomialBasis (2 * pairCount n)
  let fac : ℝ≥0∞ := (r + 1).factorial
  have he (S : Finset (Fin (2 * (2 * pairCount n)))) :
      ENNReal.ofReal (if g ∈ S then ‖b.coord S (siteLogCoefficient C W (r + 1))‖ * lam ^ S.card else 0) *
        nativeSupportMoment n S =
      fac⁻¹ * (ENNReal.ofReal (‖b.coord S Q‖ * (if g ∈ S then lam ^ S.card else 0)) *
        nativeSupportMoment n S) := by
    by_cases hg : g ∈ S
    · have hfac : (0 : ℝ) < (r + 1).factorial := by positivity
      simp only [hg, ite_true, siteLogCoefficient, map_smul, norm_smul,
        norm_inv, Complex.norm_natCast, b, Q, fac, mul_assoc]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hfac.le), ENNReal.ofReal_inv_of_pos hfac,
        ENNReal.ofReal_natCast, mul_assoc]
    · simp [hg]
  rw [Finset.sum_congr rfl (fun S _ => he S), ← Finset.mul_sum]
  simp only [ENNReal.ofReal_one, div_one] at h
  refine (mul_le_mul' (le_refl fac⁻¹) h).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

/-- A uniform geometric bound for every pinned order of the actual
charged top-shell expansion, with its first output spatial moment.
Both constants are chosen before the period and the coupling. -/
theorem topChargedLog_order_moment_reserve_bound {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r →
      ∀ (k : ℕ) (g : Fin (2 * (2 * pairCount n))),
        let C := nativeChargedCovariance n (finiteCovariance n 0 0)
        let W := nativeChargedInput n (barePotential n v)
        (∑ S : Finset (Fin (2 * (2 * pairCount n))),
          ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S
            (siteLogCoefficient C W (k + 1))‖ * lam ^ S.card else 0) * nativeSupportMoment n S) ≤
          ENNReal.ofReal (B * |v| * (1 / 2 : ℝ) ^ k) := by
  have hρ : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨γ, _, hgram⟩ := nativeChargedCovariance_gram 0 hρ
  obtain ⟨G, hG, hrow⟩ := nativeChargedCovariance_edgeMoment_bound 0 le_rfl hρ
  let R := (lam + max 1 γ) * Real.exp 1
  have hR : 1 ≤ R := by
    refine (Real.one_le_exp zero_le_one).trans
      (le_mul_of_one_le_left (Real.exp_nonneg 1) ?_)
    have h := le_max_left (1 : ℝ) γ
    linarith
  obtain ⟨B, hB, hbare⟩ := nativeCharged_bare_pinned_moment_bound hR
  let L := (4 * R) ^ 2 + 8 * G * B + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨B, L⁻¹, hB, inv_pos.mpr hL, ?_⟩
  intro n v hv k g
  have hsmall : |v| * L < 1 := (lt_div_iff₀ hL).mp (by simpa only [one_div] using hv)
  have hval : |v| * (4 * R) ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)).trans hsmall.le
    dsimp [L]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hG) hB]
  have hrate : 4 * (G * (B * |v|)) ≤ 1 / 2 := by
    have h : 8 * (G * (B * |v|)) ≤ 1 := by
      rw [show 8 * (G * (B * |v|)) = |v| * (8 * G * B) by ring]
      refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)).trans hsmall.le
      dsimp [L]
      linarith [sq_nonneg (4 * R)]
    linarith
  obtain ⟨u, w, hC, hu, hw⟩ := hgram n 0 (by simp)
  dsimp only
  refine (pinned_siteLog_order_moment_le n k _ u w hC hu hw _ ?_ hlam
    (hrow n 0 (by simp)) (fun q => pinned_activity_with_moment rfl hlam n _ q (hbare n v hval q)) g).trans ?_
  · intro U h
    by_contra hU
    exact h (chargedBare_coord_zero n v U (Or.inr hU))
  · have hBv : 0 ≤ B * |v| := mul_nonneg hB (abs_nonneg v)
    have hrate' : 4 * (ENNReal.ofReal G * ENNReal.ofReal (B * |v|)) ≤ ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hrate
    rw [ENNReal.ofReal_mul hBv, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hrate' _)

/-- Specialization of the valence-reserved estimate to the first
spatial moment alone, as used by the quartic and kinetic readouts. -/
theorem topChargedLog_order_moment_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r →
      ∀ (k : ℕ) (g : Fin (2 * (2 * pairCount n))),
        let C := nativeChargedCovariance n (finiteCovariance n 0 0)
        let W := nativeChargedInput n (barePotential n v)
        (∑ S : Finset (Fin (2 * (2 * pairCount n))),
          ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S
            (siteLogCoefficient C W (k + 1))‖ else 0) * nativeSupportMoment n S) ≤
          ENNReal.ofReal (B * |v| * (1 / 2 : ℝ) ^ k) := by
  simpa only [one_pow, mul_one] using (topChargedLog_order_moment_reserve_bound (lam := 1) le_rfl)

end TiltedIsing.Impl.Reference.GMT17Native
