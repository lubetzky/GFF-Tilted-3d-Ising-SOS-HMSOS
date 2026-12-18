-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantRegularizationGrid
import Mathlib.Tactic

/-! # Replacing the deleted logarithmic sum by the full smoothed grid sum -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG

/-- The value of the smoothing at a point of norm of order N⁻¹ has its
explicit scaling term, including exactly at a zero. -/
theorem rgQuarticLogRegularization_add_log_scale (z : ℂ) (N : ℝ) (hN : 0 < N) :
    rgQuarticLogRegularization N⁻¹ z + Real.log N =
      Real.log (1 + (N * ‖z‖)^4) / 4 := by
  have hfactor : (Complex.normSq z)^2 + (N⁻¹)^4 =
      (N⁻¹)^4 * (1 + (N * ‖z‖)^4) := by
    rw [Complex.normSq_eq_norm_sq]
    field_simp [hN.ne'] <;> ring
  unfold rgQuarticLogRegularization
  rw [hfactor, Real.log_mul (by positivity : (N⁻¹)^4 ≠ 0)
    (by positivity : 1 + (N * ‖z‖)^4 ≠ 0), Real.log_pow, Real.log_inv]
  ring

/-- For bounded shapes the two selected modes give the exact 2 log N shift.
The uniform smoothing error on the remaining grid follows from the lower
distance of every unselected mode and the fourth-power far-grid bound
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDeletedGrid_log_eq_smoothed_sum_of_comparison
    {H c L : ℝ} (hH : 0 < H) (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : ℝ × ℝ) (D : FourierTorus → ℂ) (p₁ p₂ k₁ k₂ : FourierTorus),
        IsNearestRgMomentum T.basis θ p₁ k₁ →
        IsNearestRgMomentum T.basis θ p₂ k₂ → k₁ ≠ k₂ →
        (∀ q, c * min (dist q p₁) (dist q p₂) ≤ ‖D q‖) →
        (∀ q, ‖D q‖ ≤ L * min (dist q p₁) (dist q p₂)) →
        |Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖ -
          (2 * Real.log (T.scale : ℝ) +
            ∑ k ∈ rgMomentumGrid T.basis θ, rgQuarticLogRegularization
              (T.scale : ℝ)⁻¹ (D k))| ≤ C := by
  let d := min (Real.pi / (3*H)) Real.pi
  let R := Real.pi / (4*H)
  let C₀ := (2 * ((2*R+d)/d)^2 / R^3) / (c^4 * R) / 2
  let M := L * (2 * Real.pi) * H
  let J := Real.log (1 + M^4) / 4
  have hR : 0 < R := by dsimp [R]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, d, R]; positivity
  have hJ : 0 ≤ J := by
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)
  refine ⟨C₀ + 2*J, by positivity, ?_⟩
  intro T hshape θ D p₁ p₂ k₁ k₂ h₁ h₂ hne hlo hhi
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  let A := rgMomentumGrid T.basis θ
  let F := A \ {k₁, k₂}
  let logD (k : FourierTorus) := Real.log ‖D k‖
  let sm (k : FourierTorus) := rgQuarticLogRegularization N⁻¹ (D k)
  let E (k : FourierTorus) := sm k - logD k
  let G := A.filter (fun k => R < N * dist k p₁ ∧ R < N * dist k p₂)
  have hdist {p k q : FourierTorus} (hk : IsNearestRgMomentum T.basis θ p k)
      (hq : q ∈ A) (hn : k ≠ q) : R < N * dist q p := by
    apply lt_of_lt_of_le (show R < Real.pi / (2 * H) by
      dsimp [R]
      field_simp
      nlinarith [Real.pi_pos])
    have h := mul_le_mul_of_nonneg_left (dist_ge_of_ne_nearestRgMomentum T hH hshape θ hk hq hn) hN.le
    rwa [show N * (Real.pi / (2 * (H * (T.scale : ℝ)))) = Real.pi / (2 * H) by
      change N * (Real.pi / (2 * (H * N))) = _
      field_simp] at h
  have hsub : F ⊆ G := by
    intro q hq
    obtain ⟨hqA, hqF⟩ := Finset.mem_sdiff.mp hq
    have hn₁ : k₁ ≠ q := fun he => hqF (by simp [he])
    have hn₂ : k₂ ≠ q := fun he => hqF (by simp [he])
    exact Finset.mem_filter.mpr ⟨hqA, hdist h₁ hqA hn₁, hdist h₂ hqA hn₂⟩
  have hEnonneg (q : FourierTorus) (hq : q ∈ G) : 0 ≤ E q := by
    obtain ⟨-, ha, hb⟩ := Finset.mem_filter.mp hq
    have hp₁ : 0 < dist q p₁ := pos_of_mul_pos_right (hR.trans ha) hN.le
    have hp₂ : 0 < dist q p₂ := pos_of_mul_pos_right (hR.trans hb) hN.le
    have hn : D q ≠ 0 := norm_pos_iff.mp ((mul_pos hc (lt_min hp₁ hp₂)).trans_le (hlo q))
    exact (rgQuarticLogRegularization_sub_logNorm N⁻¹ hn).1
  have hErr : 0 ≤ ∑ k ∈ F, E k ∧ (∑ k ∈ F, E k) ≤ C₀ := by
    have h := (rgFarCenters_quarticLog_error_le_of_lowerComparison T hH hshape hR hc θ p₁ p₂ D hlo).2
    exact ⟨Finset.sum_nonneg fun k hk => hEnonneg k (hsub hk),
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hEnonneg k hk)).trans h⟩
  have hSelected {p k : FourierTorus} (hk : IsNearestRgMomentum T.basis θ p k)
      (hp : p = p₁ ∨ p = p₂) : 0 ≤ sm k + Real.log N ∧ sm k + Real.log N ≤ J := by
    obtain ⟨m, hm, hmd⟩ := exists_rgMomentumGrid_dist_le T hshape θ p
    have hkp := (hk.2 m hm).trans hmd
    have hdist : min (dist k p₁) (dist k p₂) ≤ dist k p := by
      rcases hp with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hnorm : N * ‖D k‖ ≤ M := by
      calc
        _ ≤ N * (L * ((2 * Real.pi) * (H / N))) :=
          mul_le_mul_of_nonneg_left ((hhi k).trans
            (mul_le_mul_of_nonneg_left (hdist.trans hkp) hL)) hN.le
        _ = M := by dsimp [M]; field_simp
    change 0 ≤ rgQuarticLogRegularization N⁻¹ (D k) + Real.log N ∧ _
    rw [rgQuarticLogRegularization_add_log_scale _ N hN]
    refine ⟨div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num), ?_⟩
    unfold J
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (by positivity)
      (add_le_add_right (pow_le_pow_left₀ (by positivity) hnorm _) _)
  have hzero (q : FourierTorus) (hq : D q = 0) : q = p₁ ∨ q = p₂ := by
    have h := hlo q
    rw [hq, norm_zero] at h
    have hz : min (dist q p₁) (dist q p₂) ≤ 0 := by
      exact nonpos_of_mul_nonpos_right h hc
    rcases le_total (dist q p₁) (dist q p₂) with hd₁ | hd₂
    · rw [min_eq_left hd₁] at hz
      exact Or.inl (dist_eq_zero.mp (hz.antisymm dist_nonneg))
    · rw [min_eq_right hd₂] at hz
      exact Or.inr (dist_eq_zero.mp (hz.antisymm dist_nonneg))
  have hdet : Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖ = ∑ k ∈ F, logD k :=
    (deletedDeterminant_log_eq_sum_of_nearestRgMomentum T.basis θ D hzero h₁ h₂).2
  have hsplit : (∑ k ∈ F, sm k) + (sm k₁ + sm k₂) = ∑ k ∈ A, sm k := by
    have hdel : ({k₁, k₂} : Finset FourierTorus) ⊆ A := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact h₁.1
      · exact h₂.1
    have h := Finset.sum_sdiff (f := sm) hdel
    rw [Finset.sum_pair hne] at h
    exact h
  have h₁' := hSelected h₁ (Or.inl rfl)
  have h₂' := hSelected h₂ (Or.inr rfl)
  have heq : Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖ -
      (2 * Real.log N + ∑ k ∈ A, sm k) =
      -((∑ k ∈ F, E k) + (sm k₁ + Real.log N) + (sm k₂ + Real.log N)) := by
    rw [hdet, ← hsplit]
    simp only [E, Finset.sum_sub_distrib]
    ring
  change |Real.log ‖deletedDeterminant T.basis θ D k₁ k₂‖ -
    (2 * Real.log N + ∑ k ∈ A, sm k)| ≤ _
  rw [heq, abs_neg, abs_of_nonneg (add_nonneg (add_nonneg hErr.1 h₁'.1) h₂'.1)]
  linarith [hErr.1, hErr.2, h₁'.1, h₁'.2, h₂'.1, h₂'.2]

end TiltedIsing.Impl.Transfer
end
