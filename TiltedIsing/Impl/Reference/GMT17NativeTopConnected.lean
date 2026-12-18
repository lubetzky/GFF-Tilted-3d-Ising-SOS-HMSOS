-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareConnectedInput
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # The native top connected series with fixed covariance data

The bare coupling pays the rooted valence reserve without a period
dependent smallness condition. The remaining inputs of this estimate
are the row norm and Gram representation of the top covariance.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster Filter
open scoped ENNReal InnerProductSpace

private theorem preparedPotential_bare_eq (n : ℕ) (v : ℝ) :
    preparedPotential n (barePotential n v) = barePotential n v := by
  have h : rescaleEven (m := pairCount n) 1 = LinearMap.id := by
    apply (basis (pairCount n)).ext
    intro U
    simp [rescaleEven]
  rw [preparedPotential, ratio_bare, kineticPotential_bare, add_zero, sub_zero,
    inv_one, h, LinearMap.id_apply]

private theorem chargedBare_coord_zero (n : ℕ) (v : ℝ)
    (U : Finset (Fin (2 * (2 * pairCount n)))) (h₀ : U = ∅ ∨ ¬Even U.card) :
    (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (barePotential n v)) = 0 := by
  classical
  have hcoord {k : ℕ} (hk : 0 < k) (hKeven : Even k)
      (x : Fin k → Position) : (monomialBasis (2 * pairCount n)).coord U
        (nativeChargedInput n (ExteriorAlgebra.ιMulti ℂ k (fun i => siteVector n (x i)))) = 0 := by
    rw [nativeChargedInput_map_word]
    apply coord_ιMulti_eq_zero_of_card_ne
    rcases h₀ with he | he
    · simpa [he] using hk.ne
    · exact fun h => he (h ▸ hKeven)
  unfold barePotential bareHigher
  simp only [map_add, map_smul, map_sum]
  have hp (x : Site n) : (monomialBasis (2 * pairCount n)).coord U
      (nativeChargedInput n (plaquetteVertex n (liftSite x))) = 0 := by
    exact hcoord (by decide) (by decide) _
  simp_rw [hp, Finset.sum_const_zero, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro dir _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro k hk
  split_ifs
  · rw [contourVertex, map_smul, map_smul, hcoord _ (even_two_mul k), smul_zero]
    have hk₀ := (Finset.mem_Icc.mp hk).1
    omega
  · rw [map_zero, map_zero]

private theorem bare_rooted_activity_le {γ R : ℝ} (hR : R = (1 + max 1 γ) * Real.exp 1)
    (n : ℕ) (V : Algebra (2 * pairCount n)) (g : Fin (2 * (2 * pairCount n))) {δ : ℝ}
    (hmass : rootedDegreeMass g R V ≤ δ) :
    (∑' S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr V S.1‖ *
        (1 + max 1 γ) ^ S.1.card) * rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤
      ENNReal.ofReal δ := by
  classical
  let f (S : Finset (Fin (2 * (2 * pairCount n)))) :=
    ‖(monomialBasis (2 * pairCount n)).coord S V‖ * R ^ S.card
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hf (S : Finset (Fin (2 * (2 * pairCount n)))) : 0 ≤ f S :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hR₀ _)
  have hcoeff (S : Finset (Fin (2 * (2 * pairCount n)))) :
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr V S‖ * (1 + max 1 γ) ^ S.card) *
        rootedTreeExpWeight (ENNReal.ofReal 1) S = ENNReal.ofReal (f S) := by
    have he : Real.exp (S.card : ℝ) = (Real.exp 1) ^ S.card := by
      simpa only [mul_one] using Real.exp_nat_mul 1 S.card
    rw [firstTreeExpWeight_ofReal 1 zero_le_one, one_mul, he,
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [f, hR, mul_pow, Module.Basis.coord_apply, mul_assoc]
  have hsum : (∑ S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S}, f S.1) =
      rootedDegreeMass g R V := by
    unfold rootedDegreeMass
    change _ = ∑ S, if g ∈ S then f S else 0
    rw [← Finset.sum_filter,
      Finset.sum_subtype (p := fun S => g ∈ S) _ (by simp) f]
  simp_rw [hcoeff]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun S _ => hf S.1), hsum]
  exact ENNReal.ofReal_le_ofReal hmass

/-- A top-shell vacuum eventually in the period on one real interval,
conditional on a period-independent Gram and row bound for its charged line.
The connected order is the coefficient of the native Majorana step. -/
theorem topVacuum_ne_of_uniform_covariance_bounds {γ G : ℝ} (hG : 0 ≤ G)
    (hC : ∀ᶠ n : ℕ in atTop,
      let C := nativeChargedCovariance n (finiteCovariance n 0 0)
      ∃ u v : Fin (2 * pairCount n) → CorrectGramSpace,
        (∀ s t, C s t = ⟪u s, v t⟫_ℂ) ∧
        (∀ s, ‖u s‖ ≤ γ) ∧ (∀ s, ‖v s‖ ≤ γ) ∧
        ∀ g, (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      (∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
        (nativeLogCoefficient n 0 (barePotential n v) k)‖) ∧
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 := by
  let R := (1 + max 1 γ) * Real.exp 1
  have hR : 1 ≤ R := by
    refine (Real.one_le_exp zero_le_one).trans (le_mul_of_one_le_left (Real.exp_nonneg 1) ?_)
    have h := le_max_left (1 : ℝ) γ
    linarith
  obtain ⟨B, hB, hbare⟩ := nativeCharged_bare_rootedDegreeMass_bound hR
  let L := (2 * R) ^ 2 + 4 * G * B + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L⁻¹, inv_pos.mpr hL, ?_⟩
  intro v hv
  filter_upwards [hC] with n hCn
  have hsmall : |v| * L < 1 := (lt_div_iff₀ hL).mp (by simpa only [one_div] using hv)
  have hval : |v| * (2 * R) ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)).trans hsmall.le
    dsimp [L]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hG) hB]
  have hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n 0 (barePotential n v) k)‖ := by
    obtain ⟨u, w, hg, hu, hw, hrow⟩ := hCn
    have hq : 4 * (G * (B * |v|) / 1) < 1 := by
      rw [div_one, show 4 * (G * (B * |v|)) = |v| * (4 * G * B) by ring]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)) hsmall
      dsimp [L]
      linarith [sq_nonneg (2 * R)]
    refine nativeLogCoefficient_summable_of_pinned n 0 (barePotential n v) u w hu hw
      hG (mul_nonneg hB (abs_nonneg v)) zero_lt_one hq ?_ ?_ ?_ ?_ ?_
    all_goals simp only [ratio_bare, preparedPotential_bare_eq]
    · exact hg
    · exact chargedBare_coord_zero n v ∅ (Or.inl rfl)
    · intro U hU
      by_contra h
      exact hU (chargedBare_coord_zero n v U (Or.inr h))
    · exact hrow
    · intro g
      exact bare_rooted_activity_le rfl n _ g (hbare n v hval g)
  have hzero : scalarPart (barePotential n v) = 0 :=
    barePotential_lowCoord n v ∅ (by simp)
  have he := shellIntegral_connected_of_summable n 0 (barePotential n v) hzero hsum
  exact ⟨hsum, by rw [he.1]; exact Complex.exp_ne_zero _⟩

end TiltedIsing.Impl.Reference.GMT17Native
