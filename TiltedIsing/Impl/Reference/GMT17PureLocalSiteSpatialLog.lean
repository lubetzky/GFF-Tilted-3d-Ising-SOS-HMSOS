-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial

/-!
# Spatial moments of the site logarithm

The rooted BBF bound pays for the weight of the output support with the input
support weights and moments of the tree lines. Geometric summation preserves this
weight for the full site logarithm. See GMT17 §6.1 (arXiv:1406.7710) and GMT20
Eqs. (6.63)–(6.65) (arXiv:1904.07526).

This is an internal bound, with the covariance and activities
expressed in a single set of scale units.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {D : ℕ}

/-- Rooted spatial activity of the logarithm starting at order `m + 1`.
In particular the nonlinear tail, with `m = 1`, spends an extra factor `4 G δ / a`. -/
theorem siteLogTail_pinned_spatial_le (C : Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin D → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra D)
    (hWeven : ∀ U, (monomialBasis D).repr W U ≠ 0 → Even U.card)
    (sw : Finset (Fin (2 * D)) → ℝ≥0∞) (ω : Fin (2 * D) → Fin (2 * D) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2 * D)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ (r : ℕ) (τ : Fin (r + 1) → Finset (Fin (2 * D)))
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2 * D)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * D)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis D).repr W S.1‖ * (lam + max 1 γ) ^ S.1.card) * sw S.1 *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (m : ℕ) (g : Fin (2 * D)) :
    ∑ V : Finset (Fin (2 * D)), ENNReal.ofReal (‖(monomialBasis D).coord V (basisTsum (monomialBasis D) (fun r => siteLogCoefficient C W (r + m + 1)))‖ *
        (if g ∈ V then lam ^ V.card else 0)) * sw V ≤
      δ * (4 * (G * δ / ENNReal.ofReal a)) ^ m *
        (1 - 4 * (G * δ / ENNReal.ofReal a))⁻¹ := by
  set w : Finset (Fin (2 * D)) → ℝ := fun V => if g ∈ V then lam ^ V.card else 0
    with hw
  have hw0 : ∀ V, 0 ≤ w V := fun V => by
    simp only [hw]; split_ifs
    · exact pow_nonneg (by linarith) _
    · exact le_rfl
  set c := siteLogCoefficient C W with hc
  have hterm : ∀ V, ENNReal.ofReal (‖(monomialBasis D).coord V
      (basisTsum (monomialBasis D) (fun r => c (r + m + 1)))‖ * w V) ≤
      ∑' n, ENNReal.ofReal (‖(monomialBasis D).coord V (c (n + m + 1))‖ * w V) := by
    intro V
    rw [coord_basisTsum, ENNReal.ofReal_mul (norm_nonneg _)]
    calc _ ≤ (∑' n, ENNReal.ofReal ‖(monomialBasis D).coord V (c (n + m + 1))‖) * ENNReal.ofReal (w V) := by
          gcongr; exact ofReal_norm_tsum_le _
      _ = _ := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun n => (ENNReal.ofReal_mul (norm_nonneg _)).symm
  have hstep : ∀ r : ℕ, ∑ V : Finset (Fin (2 * D)),
      ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + 1))‖ * w V) * sw V ≤
      δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r := by
    intro r
    have h := pinned_coord_cumulant_spatial_le C u v hgram hu hv W hWeven r
      sw ω hmono (hglue r) hlam ha hrow hδ g
    have hfac : (0 : ℝ) < (r + 1).factorial := by positivity
    have heq : ∀ V, ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + 1))‖ * w V) * sw V =
        ((r + 1).factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (‖(monomialBasis D).coord V
          (gaussianCovarianceJointCumulant C (fun _ : Fin (r + 1) => diagSub D W))‖ * w V) * sw V) := by
      intro V
      rw [hc, siteLogCoefficient, map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
        mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hfac.le), ENNReal.ofReal_inv_of_pos hfac,
        ENNReal.ofReal_natCast, mul_assoc]
    simp only [heq, ← Finset.mul_sum]
    calc _ ≤ ((r + 1).factorial : ℝ≥0∞)⁻¹ * (((r + 1).factorial : ℝ≥0∞) *
          (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
            one_mul]
  have hweighted (V : Finset (Fin (2 * D))) :
      ENNReal.ofReal (‖(monomialBasis D).coord V
        (basisTsum (monomialBasis D) (fun r => c (r + m + 1)))‖ * w V) * sw V ≤
        ∑' r, ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + m + 1))‖ * w V) * sw V := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' (hterm V) le_rfl
  calc _ ≤ ∑ V : Finset (Fin (2 * D)), ∑' r,
        ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + m + 1))‖ * w V) * sw V :=
        Finset.sum_le_sum fun V _ => hweighted V
    _ = ∑' r, ∑ V : Finset (Fin (2 * D)),
        ENNReal.ofReal (‖(monomialBasis D).coord V (c (r + m + 1))‖ * w V) * sw V :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ ∑' r : ℕ, δ * (4 * (G * δ / ENNReal.ofReal a)) ^ (r + m) :=
        ENNReal.tsum_le_tsum fun r => hstep (r + m)
    _ = _ := by
      simp only [add_comm _ m, pow_add, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private theorem tsum_succ_eq_of_zero (f : ℕ → ℂ) (h0 : f 0 = 0) :
    (∑' n, f n) = ∑' r, f (r + 1) := by
  by_cases hs : Summable (fun r => f (r + 1))
  · calc (∑' n, f n) = f 0 + ∑' n, f (n + 1) := tsum_eq_zero_add' (f := f) hs
         _ = _ := by rw [h0, zero_add]
  · have ht : ¬ Summable f := fun h => hs ((summable_nat_add_iff 1).mpr h)
    rw [tsum_eq_zero_of_not_summable ht, tsum_eq_zero_of_not_summable hs]

private theorem siteLogSum_eq_tail (C : Matrix (Fin D) (Fin D) ℂ) (W : Algebra D) :
    siteLogSum C W = basisTsum (monomialBasis D) (fun r => siteLogCoefficient C W (r + 1)) := by
  refine (monomialBasis D).ext_elem fun V => ?_
  change (monomialBasis D).coord V (siteLogSum C W) =
    (monomialBasis D).coord V (basisTsum (monomialBasis D) (fun r => siteLogCoefficient C W (r + 1)))
  rw [siteLogSum, coord_basisTsum, coord_basisTsum]
  exact tsum_succ_eq_of_zero _ (by rw [siteLogCoefficient_zero, map_zero])

/-- Rooted spatial activity of the site logarithm, by summing the weighted cumulant bound. -/
theorem siteLogSum_pinned_spatial_le (C : Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin D → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (W : Algebra D)
    (hWeven : ∀ U, (monomialBasis D).repr W U ≠ 0 → Even U.card)
    (sw : Finset (Fin (2 * D)) → ℝ≥0∞) (ω : Fin (2 * D) → Fin (2 * D) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2 * D)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ (r : ℕ) (τ : Fin (r + 1) → Finset (Fin (2 * D)))
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2 * D)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2 * D)) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis D).repr W S.1‖ * (lam + max 1 γ) ^ S.1.card) * sw S.1 *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (g : Fin (2 * D)) :
    ∑ V : Finset (Fin (2 * D)), ENNReal.ofReal (‖(monomialBasis D).coord V (siteLogSum C W)‖ *
        (if g ∈ V then lam ^ V.card else 0)) * sw V ≤
      δ * (1 - 4 * (G * δ / ENNReal.ofReal a))⁻¹ := by
  rw [siteLogSum_eq_tail]
  have h := siteLogTail_pinned_spatial_le C u v hgram hu hv W hWeven sw ω hmono hglue hlam ha hrow hδ 0 g
  simpa only [Nat.add_zero, pow_zero, mul_one] using h

end TiltedIsing.Impl.Reference.SiteCluster
