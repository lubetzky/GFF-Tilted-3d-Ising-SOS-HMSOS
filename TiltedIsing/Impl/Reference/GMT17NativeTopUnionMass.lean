-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeRootedUnionMass
public import TiltedIsing.Impl.Reference.GMT17NativeChargedLinePower
public import TiltedIsing.Impl.Reference.GMT17NativeBareSquareMoment
import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import TiltedIsing.Impl.Reference.GMT17NativeTopMoment
import Mathlib.Tactic

/-! # The native top cumulant with internal spatial reserve

The squared diameter is a weight on the union of all the bare supports
at a perturbative order, including sites whose fields are all contracted.
It provides a spare power for truncating the vertex positions in the
period comparison of the sine jet.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster
open scoped ENNReal InnerProductSpace

private theorem nativeSupportMoment_sq_glue (n r : ℕ)
    (τ : Fin (r + 1) → Finset (Fin (2 * (2 * pairCount n))))
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (x y : Fin r → Fin (2 * (2 * pairCount n)))
    (hx : ∀ i, x i ∈ τ (firstTreeLabelledParent T i)) (hy : ∀ i, y i ∈ τ i.succ) :
    nativeSupportMoment n (Finset.univ.biUnion τ) ^ 2 ≤
      (∏ i, nativeSupportMoment n (τ i) ^ 2) * ∏ i, nativeEdgeMoment n (x i) (y i) ^ 2 := by
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow]
  exact pow_le_pow_left' (nativeSupportMoment_glue n r τ T x y hx hy) _

private theorem pinned_activity_square_of_finite {γ R : ℝ}
    (hR : R = (1 + max 1 γ) * Real.exp 1) (n : ℕ) (W : Algebra (2 * pairCount n))
    (g : Fin (2 * (2 * pairCount n))) {δ : ℝ}
    (hδ : (∑ S : Finset (Fin (2 * (2 * pairCount n))),
      ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S W‖ *
        R ^ S.card else 0) * nativeSupportMoment n S ^ 2) ≤ ENNReal.ofReal δ) :
    (∑' S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr W S.1‖ *
        (1 + max 1 γ) ^ S.1.card) * nativeSupportMoment n S.1 ^ 2 *
          rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤ ENNReal.ofReal δ := by
  classical
  let f (S : Finset (Fin (2 * (2 * pairCount n)))) :=
    ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).coord S W‖ * R ^ S.card) *
      nativeSupportMoment n S ^ 2
  have heq (S : Finset (Fin (2 * (2 * pairCount n)))) :
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr W S‖ *
        (1 + max 1 γ) ^ S.card) * nativeSupportMoment n S ^ 2 *
          rootedTreeExpWeight (ENNReal.ofReal 1) S = f S := by
    have he : Real.exp (S.card : ℝ) = (Real.exp 1) ^ S.card := by
      simpa only [mul_one] using Real.exp_nat_mul 1 S.card
    rw [firstTreeExpWeight_ofReal 1 zero_le_one, one_mul, he, mul_right_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [f, hR, mul_pow, Module.Basis.coord_apply, mul_assoc]
  simp_rw [heq, tsum_fintype]
  rw [← Finset.sum_subtype (p := fun S => g ∈ S) (s := Finset.univ.filter (fun S => g ∈ S))
    (by simp) f, Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun S _ => ?_) hδ
  by_cases hg : g ∈ S <;> simp [hg, f]

/-- The nonnegative anchored absolute tuple mass at top-shell order
`k + 1`, including its perturbative factorial. The exterior anchor
`g` belongs to the retained support; `weight` is evaluated on every
input support in the union. -/
noncomputable def topTupleMass (n : ℕ) (v : ℝ) (k : ℕ)
    (g : Fin (2 * (2 * pairCount n)))
    (weight : Finset (Fin (2 * (2 * pairCount n))) → ℝ≥0∞) : ℝ≥0∞ :=
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let W := nativeChargedInput n (barePotential n v)
  let b := monomialBasis (2 * pairCount n)
  ((k + 1).factorial : ℝ≥0∞)⁻¹ *
  ∑ τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n))),
    ∑ S : Finset (Fin (2 * (2 * pairCount n))),
      ENNReal.ofReal (‖∏ i, b.repr W (τ i)‖ *
        ‖b.coord S (gaussianCovarianceJointCumulant C (fun i => diagSub _ (b (τ i))))‖ *
        (if g ∈ S then (1 : ℝ) else 0)) * weight (Finset.univ.biUnion τ)

/-- The actual top-shell absolute tuple expansion has a uniform
geometric majorant even when the squared diameter counts internal
vertices. -/
theorem topTupleMass_square_bound :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k g,
      topTupleMass n v k g (fun S => nativeSupportMoment n S ^ 2) ≤
        ENNReal.ofReal (B * |v| * (1 / 2 : ℝ) ^ k) := by
  obtain ⟨γ, _, hgram⟩ := nativeChargedCovariance_gram 0 zero_lt_one
  obtain ⟨G, hG, hrow⟩ := nativeChargedCovariance_edgePower_bound 0 2 (ρ := 0) le_rfl zero_lt_one
  let R := (1 + max 1 γ) * Real.exp 1
  have hR : 1 ≤ R := by
    refine (Real.one_le_exp zero_le_one).trans
      (le_mul_of_one_le_left (Real.exp_nonneg 1) ?_)
    linarith [le_max_left (1 : ℝ) γ]
  obtain ⟨B, hB, hbare⟩ := nativeCharged_bare_pinned_squareMoment_bound hR
  let L := (8 * R) ^ 2 + 8 * G * B + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨B, L⁻¹, hB, inv_pos.mpr hL, ?_⟩
  intro n v hv k g
  have hsmall : |v| * L < 1 := (lt_div_iff₀ hL).mp (by simpa only [one_div] using hv)
  have hbudget : |v| * (8 * R) ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)).trans hsmall.le
    dsimp only [L]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hG) hB]
  have hrate : 4 * (G * (B * |v|)) ≤ 1 / 2 := by
    have h : 8 * (G * (B * |v|)) ≤ 1 := by
      rw [show 8 * (G * (B * |v|)) = |v| * (8 * G * B) by ring]
      refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)).trans hsmall.le
      dsimp only [L]
      linarith [sq_nonneg (8 * R)]
    linarith
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let W := nativeChargedInput n (barePotential n v)
  have heven (S : Finset (Fin (2 * (2 * pairCount n))))
      (hS : (monomialBasis (2 * pairCount n)).repr W S ≠ 0) : Even S.card := by
    by_contra h
    exact hS (chargedBare_coord_zero n v S (Or.inr h))
  obtain ⟨u, w, huv, hu, hw⟩ := hgram n 0 (by simp)
  have h := pinned_cumulant_tuple_union_mass_le C u w huv hu hw W heven k
    (fun S => nativeSupportMoment n S ^ 2) (fun i a => nativeEdgeMoment n i a ^ 2)
    (nativeSupportMoment_sq_glue n k) (lam := 1) le_rfl zero_lt_one
    (hrow n 0 (by simp)) (fun i => pinned_activity_square_of_finite rfl n W i (hbare n v hbudget i)) g
  simp only [one_pow, ENNReal.ofReal_one, div_one] at h
  unfold topTupleMass
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  have hr : 4 * (ENNReal.ofReal G * ENNReal.ofReal (B * |v|)) ≤ ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hrate
  rw [ENNReal.ofReal_mul (mul_nonneg hB (abs_nonneg v)),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul' le_rfl (pow_le_pow_left' hr _)

end TiltedIsing.Impl.Reference.GMT17Native
