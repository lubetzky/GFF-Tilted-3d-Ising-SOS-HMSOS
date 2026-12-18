-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopRatio
public import TiltedIsing.Impl.Reference.GMT17NativeQuarticMomentBound
import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Summable order bound for the actual generated top pair

The root can be any of the four flavors in the quartic readout. The
sine readout uses one flavor and spends the first spatial moment. Both
bounds apply to the same connected coefficients in GMT17 (6.52).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster Filter Topology
open scoped ENNReal

private theorem one_le_nativeSupportMoment (n : ℕ) (S : Finset (Fin (2 * (2 * pairCount n)))) :
    1 ≤ nativeSupportMoment n S := by
  rw [nativeSupportMoment, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right Metric.diam_nonneg)

/-- Every positive order of the native quartic at the top shell is
dominated uniformly in the period by a geometric sequence. -/
theorem topQuartic_order_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k : ℕ,
      ‖ell n (nativeLogCoefficient n 0 (barePotential n v) (k + 1))‖ ≤
        B * |v| * (1 / 2 : ℝ) ^ k := by
  classical
  obtain ⟨B, r, hB, hr, h⟩ := topChargedLog_order_moment_bound
  refine ⟨36864 * (4 * B), r, by positivity, hr, fun n v hv k => ?_⟩
  rw [nativeLogCoefficient_eq_charged, ratio_bare, preparedPotential_bare_eq]
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let W := nativeChargedInput n (barePotential n v)
  let V := siteLogCoefficient C W (k + 1)
  refine (ell_charged_le_pinned n V).trans ?_
  let q := B * |v| * (1 / 2 : ℝ) ^ k
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp (a : Fin 4) : (∑ S : Finset (Fin (2 * (2 * pairCount n))),
      if chargedExternalLeg n (0, a) ∈ S then
        ‖(monomialBasis (2 * pairCount n)).coord S V‖ else 0) ≤ q := by
    let f (S : Finset (Fin (2 * (2 * pairCount n)))) :=
      if chargedExternalLeg n (0, a) ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S V‖ else 0
    apply (ENNReal.ofReal_le_ofReal_iff hq).mp
    change ENNReal.ofReal (∑ S, f S) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => by dsimp only [f]; split_ifs <;> positivity)]
    refine (Finset.sum_le_sum fun S _ => ?_).trans (h n v hv k (chargedExternalLeg n (0, a)))
    exact le_mul_of_one_le_right' (one_le_nativeSupportMoment n S)
  calc
    _ ≤ 36864 * ∑ _ : Fin 4, q := by gcongr; exact hp _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, q]; ring

/-- One common summable majorant for both actual readouts of a top-shell
connected order, before taking their period limit. -/
theorem topPair_order_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k : ℕ,
      let Y := nativeLogCoefficient n 0 (barePotential n v) (k + 1)
      ‖(ell n Y, ratio n Y)‖ ≤ B * |v| * (1 / 2 : ℝ) ^ k := by
  obtain ⟨B₁, r₁, hB₁, hr₁, h₁⟩ := topQuartic_order_bound
  obtain ⟨B₂, r₂, hB₂, hr₂, h₂⟩ := topRatio_order_bound
  refine ⟨max B₁ B₂, min r₁ r₂, le_max_of_le_left hB₁, lt_min hr₁ hr₂, ?_⟩
  intro n v hv k
  simp only [Prod.norm_def]
  apply max_le
  · refine (h₁ n v (hv.trans_le (min_le_left ..)) k).trans ?_
    gcongr
    exact le_max_left ..
  · refine (h₂ n v (hv.trans_le (min_le_right ..)) k).trans ?_
    gcongr
    exact le_max_right ..

/-- For the native top step, period convergence of its fixed-order readouts
suffices for period convergence of the full generated pair. The vacuum and
domination inputs of the all-order limit are discharged on one interval. -/
theorem topPair_tendsto_of_order_limits :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ p : ℕ → ℂ × ℂ,
      (∀ k : ℕ, Tendsto (fun n =>
        let Y := nativeLogCoefficient n 0 (barePotential n v) k
        (ell n Y, ratio n Y)) atTop (𝓝 (p k))) →
      Tendsto (fun n => (ell n (finitePotential n v 1), ratio n (finitePotential n v 1)))
        atTop (𝓝 ((∑' k, (p k).1), (∑' k, (p k).2))) := by
  obtain ⟨B, r₁, hB, hr₁, horder⟩ := topPair_order_bound
  obtain ⟨r₀, hr₀, hvac⟩ := topVacuum_ne
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun v hv p hp => ?_⟩
  have hv₀ := hv.trans_le (min_le_left r₀ r₁)
  have hv₁ := hv.trans_le (min_le_right r₀ r₁)
  let M : ℕ → ℝ
    | 0 => 0
    | k + 1 => B * |v| * (1 / 2 : ℝ) ^ k
  have hM : Summable M := (summable_nat_add_iff 1).mp
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _)
  have hseries : ∀ᶠ n in atTop, scalarPart (finitePotential n v 0) = 0 ∧
      ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
        (nativeLogCoefficient n 0 (finitePotential n v 0) k)‖ :=
    (hvac v hv₀).mono fun n h => ⟨barePotential_lowCoord n v ∅ (by simp), h.1⟩
  refine (generatedPair_succ_of_order_limits v 0 p M hM hseries hp
    (Eventually.of_forall fun n k => ?_)).2
  cases k with
  | zero =>
    have hzero : nativeLogCoefficient n 0 (barePotential n v) 0 = 0 := by
      simp [nativeLogCoefficient, firstSourceOrdinaryLogCoefficient]
    simp [finitePotential, hzero, ell_zero, ratio_zero, M]
  | succ k => exact horder n v hv₁ k

end TiltedIsing.Impl.Reference.GMT17Native
