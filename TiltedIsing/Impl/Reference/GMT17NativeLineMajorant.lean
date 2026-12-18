-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeAnchoredLineMoment
public import TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import all TiltedIsing.Impl.Reference.GMT17NativePlaneMoments
import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # A common first-moment spatial envelope

At any fixed scale, the plane line and all centered finite lines have a
common summable spatial envelope on a compact ratio disc. The first
moment of their difference converges to zero along a convergent
incoming ratio. This is the line input for rooted connected sums.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology TiltedIsing.Impl.RG

private theorem summable_inverse_fourth :
    Summable (fun x : Position => ((1 + ‖realPosition x‖) ^ 4)⁻¹) := by
  let w (q : ℤ) := latticeWeight (q : ℝ)
  have hw : Summable w := by
    simpa [w] using summable_latticeWeight_sub 0 (h := 1) zero_lt_one
  have hw₀ (q : ℤ) : 0 ≤ w q := latticeWeight_nonneg _
  refine (hw.mul_of_nonneg hw hw₀ hw₀).of_nonneg_of_le (fun _ => by positivity) ?_
  intro x
  change _ ≤ w x.1 * w x.2
  have hr (i : ℝ) (hi : i ≤ ‖realPosition x‖) (h₀ : 0 ≤ i) :
      (1 + i) ^ 2 ≤ (1 + ‖realPosition x‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right hi 1) _
  have h₁ : |(x.1 : ℝ)| ≤ ‖realPosition x‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs, realPosition]
  have h₂ : |(x.2 : ℝ)| ≤ ‖realPosition x‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs, realPosition]
  dsimp only [w, latticeWeight]
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact mul_le_mul (hr _ h₁ (abs_nonneg _)) (hr _ h₂ (abs_nonneg _))
    (sq_nonneg _) (sq_nonneg _)

/-- For every fixed scale, the centered finite line and the plane line
share a summable first-moment majorant on the same compact ratio disc. -/
theorem covariance_firstMoment_common_majorant (j : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (a b : Fin 4) (x : Position),
        (1 + ‖realPosition x‖) * ‖planeCovariance j z (0, a) (-x, b)‖ ≤ M x ∧
        ∀ n : ℕ, x ∈ relativePositions n →
          (1 + ‖realPosition x‖) * ‖finiteCovariance n j z (0, a) (-x, b)‖ ≤ M x := by
  obtain ⟨P, hP, hP₀, hPbound⟩ := planeCovariance_firstMoment_majorant j hρ₀ hρ₁
  obtain ⟨C, hC, hwrap⟩ := norm_finiteCovariance_sub_plane_le j 5 hρ₀ hρ₁
  let E (x : Position) := C * ((1 + ‖realPosition x‖) ^ 4)⁻¹
  have hE (x : Position) : 0 ≤ E x := mul_nonneg hC (by positivity)
  refine ⟨fun x => P x + E x, hP.add (summable_inverse_fourth.mul_left C),
    fun x => add_nonneg (hP₀ x) (hE x), ?_⟩
  intro z hz a b x
  refine ⟨(hPbound z hz a b x).trans (le_add_of_nonneg_right (hE x)), ?_⟩
  intro n hx
  have hx' : ‖realPosition x‖ ≤ (side n : ℝ) / 2 := relativePositions_norm_le n hx
  let G := finiteCovariance n j z (0, a) (-x, b)
  let g := planeCovariance j z (0, a) (-x, b)
  have herr : ‖G - g‖ ≤ C / (1 + ‖realPosition x‖) ^ 5 := by
    refine (hwrap n z hz (0, a) (-x, b) (by simpa using hx')).trans ?_
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right hx' 1) _
  have herr' : (1 + ‖realPosition x‖) * ‖G - g‖ ≤ E x := by
    refine (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq ?_
    dsimp only [E]
    have hpos : 0 < 1 + ‖realPosition x‖ := by positivity
    field_simp [hpos.ne']
  have hnorm : ‖G‖ ≤ ‖g‖ + ‖G - g‖ := by
    calc
      ‖G‖ = ‖g + (G - g)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  calc
    _ ≤ (1 + ‖realPosition x‖) * (‖g‖ + ‖G - g‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hPbound z hz a b x) herr'

private theorem eventually_mem_relativePositions (x : Position) :
    ∀ᶠ n : ℕ in atTop, x ∈ relativePositions n := by
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with n hn
  have h₁ : |x.1| ≤ (n : ℤ) + 2 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show x.1.natAbs ≤ n + 2 from (le_max_left ..).trans (hn.trans (by omega)))
  have h₂ : |x.2| ≤ (n : ℤ) + 2 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show x.2.natAbs ≤ n + 2 from (le_max_right ..).trans (hn.trans (by omega)))
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h₁),
    Finset.mem_Icc.mpr (abs_le.mp h₂)⟩

/-- The first moment of the centered difference of the dressed lines
vanishes when the incoming ratios converge in the open unit disc. -/
theorem tendsto_finiteCovariance_firstMoment_difference_of_tendsto (j : ℕ)
    (a b : Fin 4) {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun n => ∑ x ∈ relativePositions n, (1 + ‖realPosition x‖) *
      ‖finiteCovariance n j (u n) (0, a) (-x, b) - planeCovariance j z (0, a) (-x, b)‖)
      atTop (𝓝 0) := by
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between hz
  obtain ⟨M, hM, hM₀, hMbound⟩ := covariance_firstMoment_common_majorant j
    ((norm_nonneg z).trans hzρ.le) hρ
  let F (n : ℕ) (x : Position) := (1 + ‖realPosition x‖) *
    ‖finiteCovariance n j (u n) (0, a) (-x, b) - planeCovariance j z (0, a) (-x, b)‖
  let f (n : ℕ) (x : Position) := if x ∈ relativePositions n then F n x else 0
  have hf (x : Position) : Tendsto (fun n => f n x) atTop (𝓝 0) := by
    have hl := finiteCovariance_tendsto_plane_of_tendsto j (0, a) (-x, b) hu hz
    have hconst : Tendsto (fun _ : ℕ => planeCovariance j z (0, a) (-x, b)) atTop
        (𝓝 (planeCovariance j z (0, a) (-x, b))) := tendsto_const_nhds
    have hd := (hl.sub hconst).norm.const_mul (1 + ‖realPosition x‖)
    have hlim : Tendsto (fun n => F n x) atTop (𝓝 0) := by simpa only
      [F, sub_self, norm_zero, mul_zero] using hd
    apply hlim.congr'
    filter_upwards [eventually_mem_relativePositions x] with n hn
    exact (if_pos hn).symm
  have hbound : ∀ᶠ n in atTop, ∀ x, ‖f n x‖ ≤ M x + M x := by
    filter_upwards [(tendsto_order.1 hu.norm).2 ρ hzρ] with n hn x
    by_cases hx : x ∈ relativePositions n
    · rw [show f n x = F n x from if_pos hx, Real.norm_of_nonneg (by dsimp only [F]; positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      exact add_le_add ((hMbound (u n) hn.le a b x).2 n hx) ((hMbound z hzρ.le a b x).1)
    · rw [show f n x = 0 from if_neg hx, norm_zero]
      exact add_nonneg (hM₀ x) (hM₀ x)
  have h := tendsto_tsum_of_dominated_convergence (hM.add hM) hf hbound
  have heq (n : ℕ) : (∑' x, f n x) = ∑ x ∈ relativePositions n, F n x := by
    rw [tsum_eq_sum (s := relativePositions n) (fun x hx => if_neg hx)]
    exact Finset.sum_congr rfl fun x hx => if_pos hx
  simpa only [heq, F, tsum_zero] using h

end TiltedIsing.Impl.Reference.GMT17Native
