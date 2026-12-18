-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantAnnular
public import TiltedIsing.Impl.Transfer.DeletedDeterminantPeriodicHessian
import Mathlib.Tactic

/-! # Far-grid error of the smooth deleted-determinant regularization -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG

/-- On the grid centers outside the two (R/N) neighborhoods, replacing
the logarithm by its quartic regularization costs a bounded total. This is
the smoothing error in the centered-cell estimate (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). The
local lower bound is the simple-zero comparison, extended away from the
zeros by compactness. -/
theorem rgFarCenters_quarticLog_error_le_of_lowerComparison
    (T : RGTorusShape) {H R c : ℝ} (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hR : 0 < R) (hc : 0 < c) (θ : ℝ × ℝ) (p₁ p₂ : FourierTorus)
    (D : FourierTorus → ℂ)
    (hD : ∀ q, c * min (dist q p₁) (dist q p₂) ≤ ‖D q‖) :
    let d := min (Real.pi / (3*H)) Real.pi
    let N : ℝ := T.scale
    let G := (rgMomentumGrid T.basis θ).filter (fun k =>
      R < N * dist k p₁ ∧ R < N * dist k p₂)
    0 ≤ (∑ k ∈ G, (rgQuarticLogRegularization N⁻¹ (D k) - Real.log ‖D k‖)) ∧
      (∑ k ∈ G, (rgQuarticLogRegularization N⁻¹ (D k) - Real.log ‖D k‖)) ≤
        (2 * ((2*R+d)/d)^2 / R^3) / (c^4 * R) / 2 := by
  intro d N G
  let E (k : FourierTorus) := rgQuarticLogRegularization N⁻¹ (D k) - Real.log ‖D k‖
  let x (k : FourierTorus) := N * dist k p₁
  let y (k : FourierTorus) := N * dist k p₂
  let m (k : FourierTorus) := min (x k) (y k)
  let L := 2 * ((2*R+d)/d)^2 / R^3
  let J := 4 * (c^4 * R)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hJ : 0 < J := by dsimp [J]; positivity
  have hs (k : FourierTorus) (hk : k ∈ G) : R < x k ∧ R < y k :=
    (Finset.mem_filter.mp hk).2
  have hm (k : FourierTorus) (hk : k ∈ G) : R < m k :=
    lt_min (hs k hk).1 (hs k hk).2
  have hcomp (k : FourierTorus) : c * m k ≤ N * ‖D k‖ := by
    have h := mul_le_mul_of_nonneg_left (hD k) hN.le
    dsimp only [m, x, y]
    rw [← mul_min_of_nonneg _ _ hN.le]
    simpa only [mul_left_comm c N, ← mul_assoc] using h
  have hnonzero (k : FourierTorus) (hk : k ∈ G) : D k ≠ 0 := by
    have hp : 0 < N * ‖D k‖ := (mul_pos hc (hR.trans (hm k hk))).trans_le (hcomp k)
    exact norm_pos_iff.mp ((mul_pos_iff_of_pos_left hN).mp hp)
  have hpoint (k : FourierTorus) (hk : k ∈ G) :
      E k ≤ J⁻¹ * (((x k)^3)⁻¹ + ((y k)^3)⁻¹) := by
    have hmp : 0 < m k := hR.trans (hm k hk)
    have hcm : 0 < c * m k := mul_pos hc hmp
    have hinv : N⁻¹ / ‖D k‖ ≤ (c * m k)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ hcm (hcomp k)
    have hpow : (N⁻¹ / ‖D k‖)^4 ≤ ((c * m k)⁻¹)^4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    have hcmp : ((c * m k)⁻¹)^4 / 4 ≤ J⁻¹ * ((m k)^3)⁻¹ := by
      calc
        _ = 1 / (4 * (c * m k)^4) := by field_simp
        _ ≤ 1 / (J * (m k)^3) := by
          apply one_div_le_one_div_of_le (by positivity)
          calc
            J * (m k)^3 = (4 * c^4 * (m k)^3) * R := by dsimp [J]; ring
            _ ≤ (4 * c^4 * (m k)^3) * m k :=
              mul_le_mul_of_nonneg_left (hm k hk).le (by positivity)
            _ = 4 * (c * m k)^4 := by ring
        _ = _ := by rw [one_div, mul_inv]
    have hmin : ((m k)^3)⁻¹ ≤ ((x k)^3)⁻¹ + ((y k)^3)⁻¹ := by
      dsimp only [m]
      rcases le_total (x k) (y k) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity : 0 ≤ ((y k)^3)⁻¹)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity : 0 ≤ ((x k)^3)⁻¹)
    exact ((rgQuarticLogRegularization_sub_logNorm N⁻¹ (hnonzero k hk)).2.trans
      ((div_le_div_of_nonneg_right hpow (by norm_num)).trans hcmp)).trans
        (mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hJ.le))
  have hx : (∑ k ∈ G, ((x k)^3)⁻¹) ≤ L :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (show G ⊆ (rgMomentumGrid T.basis θ).filter (fun k => R < x k) from fun k hk =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (hs k hk).1⟩)
      (fun k _ _ => by dsimp [x]; positivity)).trans
        (rgMomentumGrid_sum_invCube_far_le T hH hshape hR θ p₁)
  have hy : (∑ k ∈ G, ((y k)^3)⁻¹) ≤ L :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (show G ⊆ (rgMomentumGrid T.basis θ).filter (fun k => R < y k) from fun k hk =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (hs k hk).2⟩)
      (fun k _ _ => by dsimp [y]; positivity)).trans
        (rgMomentumGrid_sum_invCube_far_le T hH hshape hR θ p₂)
  refine ⟨Finset.sum_nonneg (fun k hk =>
    (rgQuarticLogRegularization_sub_logNorm N⁻¹ (hnonzero k hk)).1), ?_⟩
  change (∑ k ∈ G, E k) ≤ L / (c^4 * R) / 2
  calc
    _ ≤ ∑ k ∈ G, J⁻¹ * (((x k)^3)⁻¹ + ((y k)^3)⁻¹) :=
      Finset.sum_le_sum hpoint
    _ = J⁻¹ * ((∑ k ∈ G, ((x k)^3)⁻¹) + (∑ k ∈ G, ((y k)^3)⁻¹)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ J⁻¹ * (L + L) := mul_le_mul_of_nonneg_left (add_le_add hx hy) (inv_nonneg.mpr hJ.le)
    _ = L / (c^4 * R) / 2 := by dsimp [J]; ring

end TiltedIsing.Impl.Transfer

end
