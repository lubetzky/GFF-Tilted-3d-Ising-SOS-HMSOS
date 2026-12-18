-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingHistory
import Mathlib.Tactic

/-! # Winding recurrence with sampled outgoing representatives -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The sampled chart history inherits the winding estimate on the
one-shell comparison ball. Measure the response between the inputs
including the incoming kinetic correction. Compare the finite shell on
the periodized sampled input with the periodized raw output. Adding the
sampled-minus-raw shift to the finite result cancels exactly in the
distance to the next sampled chart (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledChartHistory_winding_of_shells
    (a c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]],
      ∀ (D : InfraredShellData) (first : ℕ) (N : ℝ) (d : ℕ)
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
        (g : SourceRGNormalizedShells) (κ ρ : ℝ) (cΓ : ℕ → ℝ) (hρ : 0 < ρ)
        (ζ : ℕ → ℂ) (A sampled rawBulk : ℕ → FiniteVolumeJetChart Γ)
        (U₀ : FiniteVolumeJetChart Γ) (J : ℕ) (B : ℝ) (R : ℕ → ℝ),
      let s j := infraredScale D (first + j)
      let hs (j : ℕ) : 0 < s j := div_pos D.dStar.property (by positivity)
      let shell j V := witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j))
        (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j) (ζ j) V r)
      let shift j := sampled (j + 1) - rawBulk j
      let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift U₀
      0 ≤ B →
      (∀ j ≤ J, a ≤ N * s j) →
      ‖U₀ - sampled 0‖ ≤ B * Real.exp (-c * Real.sqrt (N * s 0)) →
      (∀ j < J, ∀ V W, ‖V‖ ≤ R j → ‖W‖ ≤ R j →
        ‖shell j V - shell j W‖ ≤ 8 * ‖V - W‖) →
      (∀ j < J, ‖shell j (sampled j + A j) - rawBulk j‖ ≤
        B * Real.exp (-c * Real.sqrt (N * s (j + 1)))) →
      (∀ j ≤ J, ‖sampled j + A j‖ + B * K * Real.exp (-c' * Real.sqrt (N * s j)) ≤ R j) →
      ∀ j ≤ J, ‖U j + A j‖ ≤ R j ∧
        ‖U j - sampled j‖ ≤ B * K * Real.exp (-c' * Real.sqrt (N * s j)) := by
  obtain ⟨K₀, hK₀⟩ := finiteVolumeWinding_prefix_le_of_step a 3 c c' ha hc' hcc'
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro Γ _ D first N d τ hτ g κ ρ cΓ hρ ζ A sampled rawBulk U₀ J B R
    s hs shell shift U hB hstop hinit hresponse hdefect hmargin
  let x j := N * s j
  let error j := ‖U j - sampled j‖
  let envelope j := B * K * Real.exp (-c' * Real.sqrt (x j))
  have hx (j : ℕ) : x (j + 1) * Real.exp (Real.log 2) = x j := by
    dsimp only [x, s]
    rw [← Nat.add_assoc, infraredScale_succ, Real.exp_log (by norm_num)]
    ring
  have hconstant : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have hdiff (j : ℕ) :
      U j + A j - (sampled j + A j) = U j - sampled j := add_sub_add_right_eq_sub _ _ _
  have hreference (j : ℕ) (hj : j ≤ J) : ‖sampled j + A j‖ ≤ R j :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB hK.le) (Real.exp_pos _).le)).trans (hmargin j hj)
  have hstep (j : ℕ) (hj : j < J) (hball : ‖U j + A j‖ ≤ R j) :
      error (j + 1) ≤ Real.exp (3 * Real.log 2) * error j +
        B * Real.exp (-c * Real.sqrt (x (j + 1))) := by
    have he : U (j + 1) - sampled (j + 1) = shell j (U j + A j) - rawBulk j := by
      change shell j (U j + A j) + (sampled (j + 1) - rawBulk j) - sampled (j + 1) = _
      abel
    change ‖U (j + 1) - sampled (j + 1)‖ ≤ _
    rw [he, hconstant]
    have hr := hresponse j hj (U j + A j) (sampled j + A j) hball (hreference j hj.le)
    rw [hdiff] at hr
    exact (norm_sub_le_norm_sub_add_norm_sub _ (shell j (sampled j + A j)) _).trans
      (add_le_add hr (hdefect j hj))
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := hK₀ x error B hB j (norm_nonneg _) (fun k _ => hx k) hinit
      (fun k hk => hstep k (hk.trans_le hj) (ih k hk (hk.le.trans hj)).1) (hstop j hj)
    have he' : error j ≤ envelope j := he.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hB)
        (Real.exp_pos _).le)
    have htri := norm_sub_le_norm_sub_add_norm_sub (U j + A j) (sampled j + A j) 0
    rw [sub_zero, sub_zero, hdiff, add_comm ‖U j - sampled j‖] at htri
    exact ⟨htri.trans ((add_le_add le_rfl he').trans (hmargin j hj)), he'⟩

end TiltedIsing.Impl.Transfer
