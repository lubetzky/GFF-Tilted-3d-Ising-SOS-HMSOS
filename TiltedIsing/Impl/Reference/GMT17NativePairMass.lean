-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopPair
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Summation of a geometric majorant for the generated readouts

The quartic and sine ratio are linear in the connected output. The
vacuum is handled in the connected-series identity before estimating
the pair.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG Filter

/-- A common geometric bound on the two positive-order readouts bounds
the pair from the actual normalized connected step. -/
theorem connectedStep_pair_bound_of_orders (n j : ℕ) (V : Alg (pairCount n))
    (hV : scalarPart V = 0)
    (hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n j V k)‖) {B : ℝ} (hB : 0 ≤ B)
    (horder : ∀ k : ℕ,
      let Y := nativeLogCoefficient n j V (k + 1)
      ‖(ell n Y, ratio n Y)‖ ≤ B * (1 / 2 : ℝ) ^ k) :
    ‖(ell n (connectedStep n j V), ratio n (connectedStep n j V))‖ ≤ 2 * B := by
  let f k := let Y := nativeLogCoefficient n j V k; (ell n Y, ratio n Y)
  let F k := B * (1 / 2 : ℝ) ^ k
  have hF : Summable F :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left B
  have hs : Summable fun k => ‖f (k + 1)‖ :=
    hF.of_nonneg_of_le (fun _ => norm_nonneg _) horder
  have h₀ : f 0 = 0 := by
    have h0 : nativeLogCoefficient n j V 0 = 0 := by
      simp [nativeLogCoefficient, firstSourceOrdinaryLogCoefficient]
    simp [f, h0, ell_zero, ratio_zero]
  have hs₁ : Summable (fun k => (f k).1) :=
    (summable_nat_add_iff 1).mp
      (Summable.of_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => le_max_left _ _)))
  have hs₂ : Summable (fun k => (f k).2) :=
    (summable_nat_add_iff 1).mp
      (Summable.of_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => le_max_right _ _)))
  have hpair : (ell n (connectedStep n j V), ratio n (connectedStep n j V)) = ∑' k, f k := by
    rw [connectedStep_readouts_of_summable n j V hV hsum]
    exact (HasSum.prodMk hs₁.hasSum hs₂.hasSum).tsum_eq.symm
  rw [hpair, tsum_eq_zero_add' hs.of_norm, h₀, zero_add]
  calc
    _ ≤ ∑' k, ‖f (k + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, F k := hs.tsum_le_tsum horder hF
    _ = 2 * B := by
      dsimp only [F]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring

/-- The actual top ratio is linear in the small bare coupling in
absolute value, with a constant uniform in the period. -/
theorem topVacuum_and_firstRatio_linear :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 ∧
      ‖ratio n (finitePotential n v 1)‖ ≤ B * |v| := by
  obtain ⟨B, r₁, hB, hr₁, horder⟩ := topPair_order_bound
  obtain ⟨r₀, hr₀, hvac⟩ := topVacuum_ne
  refine ⟨2 * B, min r₀ r₁, by positivity, lt_min hr₀ hr₁, ?_⟩
  intro v hv
  filter_upwards [hvac v (hv.trans_le (min_le_left ..))] with n hn
  refine ⟨hn.2, ?_⟩
  have hp := connectedStep_pair_bound_of_orders n 0 (barePotential n v)
    (barePotential_lowCoord n v ∅ (by simp)) hn.1 (mul_nonneg hB (abs_nonneg v))
    (horder n v (hv.trans_le (min_le_right ..)))
  rw [finitePotential_one, firstOutput, mul_assoc]
  exact (le_max_right _ _).trans hp

end TiltedIsing.Impl.Reference.GMT17Native
