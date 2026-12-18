-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellGeometry
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Extending the local simple-zero comparison to the Fourier torus -/

public section

namespace TiltedIsing.Impl.Transfer

open Set

/-- A continuous dispersion with only the two specified zeros and a
linear lower bound in neighborhoods of both has a global lower bound
by distance to the zero pair. This supplies the comparison used in
the far-grid smoothing estimate of the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
theorem rgDispersion_globalLowerBound_of_localSimpleZeros
    (D : FourierTorus → ℂ) (hD : Continuous D) (p₁ p₂ : FourierTorus)
    (hzero : ∀ q, D q = 0 → q = p₁ ∨ q = p₂)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hlocal : ∀ p, p = p₁ ∨ p = p₂ →
      ∀ q, dist q p < r → c * dist q p ≤ ‖D q‖) :
    ∃ a : ℝ, 0 < a ∧ ∀ q, a * min (dist q p₁) (dist q p₂) ≤ ‖D q‖ := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g := fun q : FourierTorus => min (dist q p₁) (dist q p₂)
  let S := {q | r ≤ g q}
  have hg : Continuous g := (continuous_id.dist continuous_const).min
    (continuous_id.dist continuous_const)
  have hlocal' (q : FourierTorus) (hq : g q < r) : c * g q ≤ ‖D q‖ := by
    rcases le_total (dist q p₁) (dist q p₂) with h | h
    · simpa only [g, min_eq_left h] using hlocal p₁ (Or.inl rfl) q
        (by simpa only [g, min_eq_left h] using hq)
    · simpa only [g, min_eq_right h] using hlocal p₂ (Or.inr rfl) q
        (by simpa only [g, min_eq_right h] using hq)
  by_cases hs : S.Nonempty
  · have hS : IsCompact S := isCompact_univ.of_isClosed_subset
      (isClosed_le continuous_const hg) (subset_univ _)
    obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hs hD.norm.continuousOn
    have hne : D q₀ ≠ 0 := by
      intro h
      change r ≤ g q₀ at hq₀
      rcases hzero q₀ h with hp | hp
      · rw [hp, show g p₁ = 0 by simp [g, min_eq_left dist_nonneg]] at hq₀
        exact (not_le_of_gt hr) hq₀
      · rw [hp, show g p₂ = 0 by simp [g, min_eq_right dist_nonneg]] at hq₀
        exact (not_le_of_gt hr) hq₀
    obtain ⟨qmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set FourierTorus).Nonempty) hg.continuousOn
    let L := g qmax + 1
    have hL : 0 < L := by dsimp [L, g]; positivity
    have hcost (q : FourierTorus) : g q ≤ L :=
      (hmax (Set.mem_univ q)).trans (by dsimp [L]; linarith)
    let a := min c (‖D q₀‖ / L)
    refine ⟨a, lt_min hc (div_pos (norm_pos_iff.mpr hne) hL), fun q => ?_⟩
    change a * g q ≤ ‖D q‖
    by_cases hq : q ∈ S
    · calc
        _ ≤ (‖D q₀‖ / L) * g q :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by dsimp [g]; positivity)
        _ ≤ (‖D q₀‖ / L) * L :=
          mul_le_mul_of_nonneg_left (hcost q) (by positivity)
        _ = ‖D q₀‖ := div_mul_cancel₀ _ hL.ne'
        _ ≤ ‖D q‖ := hmin hq
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by dsimp [g]; positivity)).trans
        (hlocal' q (lt_of_not_ge hq))
  · refine ⟨c, hc, fun q => hlocal' q (lt_of_not_ge ?_)⟩
    exact fun hq => hs ⟨q, hq⟩

/-- The two-sided linear comparison at one zero gives the bounded
logarithmic error, with an explicit uniform constant (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgLogDispersion_localComparison_of_normBounds
    {f : ℂ} {r c C : ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 < C)
    (hl : c * r ≤ ‖f‖) (hu : ‖f‖ ≤ C * r) :
    |Real.log ‖f‖ - Real.log r| ≤ max |Real.log c| |Real.log C| := by
  have hf : 0 < ‖f‖ := (mul_pos hc hr).trans_le hl
  have h₁ := Real.strictMonoOn_log.monotoneOn (show c*r ∈ Ioi (0 : ℝ) from mul_pos hc hr)
    (show ‖f‖ ∈ Ioi (0 : ℝ) from hf) hl
  have h₂ := Real.strictMonoOn_log.monotoneOn (show ‖f‖ ∈ Ioi (0 : ℝ) from hf)
    (show C*r ∈ Ioi (0 : ℝ) from mul_pos hC hr) hu
  rw [Real.log_mul hc.ne' hr.ne'] at h₁
  rw [Real.log_mul hC.ne' hr.ne'] at h₂
  apply abs_le.mpr
  constructor
  · have hL := (le_max_left |Real.log c| |Real.log C|).trans' (neg_le_abs (Real.log c))
    linarith
  · have hU := (le_abs_self (Real.log C)).trans (le_max_right |Real.log c| |Real.log C|)
    linarith

end TiltedIsing.Impl.Transfer

end
