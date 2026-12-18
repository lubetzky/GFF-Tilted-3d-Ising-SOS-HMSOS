-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeSecondInputMass
public import TiltedIsing.Impl.Reference.GMT17NativePreparedDegree
import all TiltedIsing.Impl.Reference.GMT17NativeTopMoment
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Anchored connected orders of the second shell

The actual second shell uses the first generated ratio. The geometric
bound and the vacuum proof both use the rooted mass of its prepared
potential, with the first spatial moment retained for the outgoing jet.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster Filter
open scoped ENNReal InnerProductSpace

private theorem charged_activity_unweighted_le (n : ℕ) (V : Algebra (2 * pairCount n))
    (γ : ℝ) (g : Fin (2 * (2 * pairCount n))) (δ : ℝ)
    (h : rootedSpatialMass (nativeGeneratorPosition n) g ((1 + max 1 γ) * Real.exp 1) V ≤ δ) :
    (∑' S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr V S.1‖ *
        (1 + max 1 γ) ^ S.1.card) * rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤
          ENNReal.ofReal δ := by
  have hm := pinned_activity_with_moment rfl (lam := 1) le_rfl n V g
    ((ofReal_nativeRootedSpatialMass n g (by positivity) V).symm.trans_le
      (ENNReal.ofReal_le_ofReal h))
  refine (ENNReal.tsum_le_tsum fun S => ?_).trans hm
  have hS : 1 ≤ nativeSupportMoment n S.1 := by
    rw [nativeSupportMoment, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right Metric.diam_nonneg)
  exact mul_le_mul' (le_mul_of_one_le_right' hS) le_rfl

private theorem charged_row_unweighted_le (n : ℕ) (C : Matrix (Fin (2 * pairCount n))
    (Fin (2 * pairCount n)) ℂ) (G : ℝ)
    (h : ∀ g, (∑' g', 2 * genKernel C g g' * nativeEdgeMoment n g g') ≤ ENNReal.ofReal G) :
    ∀ g, (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G := by
  intro g
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans (h g)
  apply le_mul_of_one_le_right'
  rw [nativeEdgeMoment, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right dist_nonneg)

/-- The returned quartic and sine ratio are controlled by the same
rooted first moments of the charged exterior polynomial. -/
theorem chargedPair_bound_of_rooted (n : ℕ) (W : Algebra (2 * pairCount n))
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ g : Fin (2 * (2 * pairCount n)),
      rootedSpatialMass (nativeGeneratorPosition n) g 1 W ≤ a) :
    let Y := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n)) W
    ‖(ell n Y, ratio n Y)‖ ≤ 147456 * a := by
  dsimp only
  rw [Prod.norm_def]
  apply max_le
  · refine (ell_charged_le_pinned n W).trans ?_
    have hs (b : Fin 4) : (∑ S : Finset (Fin (2 * (2 * pairCount n))),
        if chargedExternalLeg n (0, b) ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S W‖ else 0) ≤ a := by
      refine (Finset.sum_le_sum fun S _ => ?_).trans (h (chargedExternalLeg n (0, b)))
      by_cases hS : chargedExternalLeg n (0, b) ∈ S
      · simp only [hS, ite_true, one_pow, one_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) (by unfold supportDiameterWeight; exact le_add_of_nonneg_right Metric.diam_nonneg)
      · simp [hS]
    calc
      _ ≤ 36864 * ∑ _ : Fin 4, a := by gcongr; exact hs _
      _ = _ := by simp; ring
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    refine (ratio_charged_le_pinned_moment n W).trans ?_
    have he := ofReal_nativeRootedSpatialMass n (chargedExternalLeg n (0, 0)) zero_le_one W
    simp only [one_pow, mul_one] at he
    rw [← he, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [h (chargedExternalLeg n (0, 0))])

/-- The two actual native vacua are eventually nonzero on an interval
independent of the period. The second connected coefficients have a
common geometric majorant for the quartic and sine readouts. -/
theorem secondVacuum_and_pair_order_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      let V := finitePotential n v 1
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 ∧
      scalarPart (shellIntegral n 1 V) ≠ 0 ∧
      (∀ U, Summable fun k => ‖(basis (pairCount n)).coord U (nativeLogCoefficient n 1 V k)‖) ∧
      ∀ k : ℕ, let Y := nativeLogCoefficient n 1 V (k + 1)
        ‖(ell n Y, ratio n Y)‖ ≤ B * |v| * (1 / 2 : ℝ) ^ k := by
  obtain ⟨γ, _, hgram⟩ := nativeChargedCovariance_gram 1 (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨G, hG, hrow⟩ := nativeChargedCovariance_edgeMoment_bound 1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let R := (1 + max 1 γ) * Real.exp 1
  have hR : 1 ≤ R := by
    refine (Real.one_le_exp zero_le_one).trans
      (le_mul_of_one_le_left (Real.exp_nonneg 1) ?_)
    linarith [le_max_left (1 : ℝ) γ]
  obtain ⟨B, r₀, hB, hr₀, hmass⟩ := secondPrepared_charged_mass hR
  let L := 8 * G * B + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨147456 * B, min r₀ L⁻¹, by positivity, lt_min hr₀ (inv_pos.mpr hL), ?_⟩
  intro v hv
  have hsmall : |v| * L < 1 :=
    (lt_div_iff₀ hL).mp (by simpa only [one_div] using hv.trans_le (min_le_right ..))
  have hrate : 4 * (G * (B * |v|)) ≤ 1 / 2 := by
    have h : 8 * (G * (B * |v|)) ≤ 1 := by
      rw [show 8 * (G * (B * |v|)) = |v| * (8 * G * B) by ring]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg v)).trans
        hsmall.le
    linarith
  filter_upwards [hmass v (hv.trans_le (min_le_left ..))] with n hn
  let V := finitePotential n v 1
  let z := ratio n V
  let C := nativeChargedCovariance n (finiteCovariance n 1 z)
  let W := nativeChargedInput n (preparedPotential n V)
  have hV : scalarPart V = 0 := finitePotential_succ_scalar_zero_of_vacuum_ne n 0 v hn.1
  have hW₀ : (monomialBasis (2 * pairCount n)).repr W ∅ = 0 :=
    prepared_charged_coord_zero_of_scalar n 1 v hV ∅ (Or.inl rfl)
  have hWeven (U : Finset (Fin (2 * (2 * pairCount n))))
      (hu : (monomialBasis (2 * pairCount n)).repr W U ≠ 0) : Even U.card := by
    by_contra hU
    exact hu (prepared_charged_coord_zero_of_scalar n 1 v hV U (Or.inr hU))
  obtain ⟨a, b, hab, ha, hb⟩ := hgram n z hn.2.1
  have hrowₙ : ∀ g, (∑' i, 2 * genKernel C g i * nativeEdgeMoment n g i) ≤ ENNReal.ofReal G :=
    hrow n z hn.2.1
  have hBv : 0 ≤ B * |v| := mul_nonneg hB (abs_nonneg v)
  have hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U (nativeLogCoefficient n 1 V k)‖ :=
    nativeLogCoefficient_summable_of_pinned n 1 V a b ha hb hG hBv zero_lt_one
      (by rw [div_one]; exact hrate.trans_lt (by norm_num)) hab hW₀ hWeven
      (charged_row_unweighted_le n C G hrowₙ)
      (fun g => charged_activity_unweighted_le n W γ g (B * |v|) (hn.2.2 g))
  refine ⟨hn.1, ?_, hsum, ?_⟩
  · rw [(shellIntegral_connected_of_summable n 1 V hV hsum).1]
    exact Complex.exp_ne_zero _
  · intro k
    have hk : 0 ≤ B * |v| * (1 / 2 : ℝ) ^ k := by positivity
    have hp g : rootedSpatialMass (nativeGeneratorPosition n) g 1
        (siteLogCoefficient C W (k + 1)) ≤ B * |v| * (1 / 2 : ℝ) ^ k := by
      apply (ENNReal.ofReal_le_ofReal_iff hk).mp
      rw [ofReal_nativeRootedSpatialMass n g zero_le_one]
      refine (pinned_siteLog_order_moment_le n k C a b hab ha hb W hWeven (lam := 1) le_rfl hrowₙ
        (fun i => pinned_activity_with_moment rfl (lam := 1) le_rfl n W i
          ((ofReal_nativeRootedSpatialMass n i (by positivity) W).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hn.2.2 i)))) g).trans ?_
      have hr : 4 * (ENNReal.ofReal G * ENNReal.ofReal (B * |v|)) ≤ ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hrate
      rw [ENNReal.ofReal_mul hBv, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hr _)
    rw [mul_assoc (147456 : ℝ) B |v|, mul_assoc (147456 : ℝ) (B * |v|)]
    dsimp only
    rw [nativeLogCoefficient_eq_charged]
    exact chargedPair_bound_of_rooted n _ hk hp

/-- Both generated ratios of the first two shells lie in the same
prescribed compact disc on a common period-independent interval. -/
theorem twoVacua_and_ratios {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 ∧
      scalarPart (shellIntegral n 1 (finitePotential n v 1)) ≠ 0 ∧
      ‖ratio n (finitePotential n v 1)‖ ≤ ρ ∧
      ‖ratio n (finitePotential n v 2)‖ ≤ ρ := by
  obtain ⟨B, r₂, hB, hr₂, hsecond⟩ := secondVacuum_and_pair_order_bound
  obtain ⟨r₁, hr₁, hfirst⟩ := topVacuum_and_firstRatio hρ
  have hBp : 0 < 2 * B + 1 := by positivity
  refine ⟨min (min r₁ r₂) (ρ / (2 * B + 1)), lt_min (lt_min hr₁ hr₂) (div_pos hρ hBp), ?_⟩
  intro v hv
  have hv₁ := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv₂ := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  filter_upwards [hfirst v hv₁, hsecond v hv₂] with n h₁ h₂
  refine ⟨h₁.1, h₂.2.1, h₁.2, ?_⟩
  have hV : scalarPart (finitePotential n v 1) = 0 :=
    finitePotential_succ_scalar_zero_of_vacuum_ne n 0 v h₁.1
  have hp := connectedStep_pair_bound_of_orders n 1 (finitePotential n v 1)
    hV h₂.2.2.1 (mul_nonneg hB (abs_nonneg v)) h₂.2.2.2
  have hstep : finitePotential n v 2 = connectedStep n 1 (finitePotential n v 1) :=
    (finitePotential_two n v).trans (congrArg (connectedStep n 1) (finitePotential_one n v).symm)
  rw [hstep]
  have hsmall := (lt_div_iff₀ hBp).mp (hv.trans_le (min_le_right ..))
  calc
    _ ≤ 2 * (B * |v|) := (le_max_right _ _).trans hp
    _ ≤ |v| * (2 * B + 1) := by nlinarith [abs_nonneg v]
    _ ≤ ρ := hsmall.le

end TiltedIsing.Impl.Reference.GMT17Native
