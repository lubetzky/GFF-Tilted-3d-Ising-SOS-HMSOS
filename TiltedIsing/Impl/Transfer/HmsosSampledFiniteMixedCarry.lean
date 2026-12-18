-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
import Mathlib.Tactic

/-! # Measured engineering weights under the pairless carry -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

theorem hmsosSampledFiniteMixed_spatialWeight_pos
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    0 < hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q := by
  unfold hmsosSampledFiniteMixed_spatialWeight finiteVolumeJetBBFPositionWeight hmsosSampledFiniteMixedWeight
  positivity

/-- A larger shell scale and its spatial weight dominate the pure
engineering weight at the stop. Every derivative power is retained
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_terminalWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {κ ρ s t : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (ht : s ≤ t)
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    hmsosSampledFiniteMixedWeight Γ s ρ q ≤ hmsosSampledFiniteMixed_spatialWeight Γ κ ρ t q := by
  unfold hmsosSampledFiniteMixed_spatialWeight
  have hW : 1 ≤ finiteVolumeJetBBFPositionWeight Γ κ t (fun i => (q.2 i).2) :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  apply le_trans _ (le_mul_of_one_le_left
    (hmsosSampledFiniteMixedWeight_nonneg Γ (hs.trans ht) hρ q) hW)
  unfold hmsosSampledFiniteMixedWeight
  gcongr

/-- The uncontracted difference of two signed input words costs at
most its incoming mass. The field normalization is included at the
full exterior degree and the derivative and spatial reserves improve
under halving (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_pairlessCarry_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (z : ℂ) (hz : ‖z‖ ^ 2 ≤ 2)
    (K P : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    let scale (L : HmsosSampledShellAbsoluteWord Γ d → ℂ) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      z ^ (2 * (q.1.val + 1)) * L q
    (∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ (s / 2) q *
        ‖hmsosSampledShell_alternatingAbsoluteRow Γ (scale K) q -
          hmsosSampledShell_alternatingAbsoluteRow Γ (scale P) q‖) ≤
      ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q - P q‖ := by
  intro scale
  have hs' : 0 ≤ s / 2 := by positivity
  let W := hmsosSampledFiniteMixed_spatialWeight Γ κ ρ (s / 2) (d := d)
  have hW (q) : 0 ≤ W q := mul_nonneg (Real.exp_nonneg _)
    (hmsosSampledFiniteMixedWeight_nonneg Γ hs' hρ q)
  refine (hmsosSampledShell_alternatingAbsoluteRow_defect_le Γ (scale K) (scale P) W hW
    (hmsosSampledFiniteMixed_spatialWeight_perm Γ κ ρ (s / 2))).trans ?_
  have hhalf : Real.sqrt (s / 2) * ‖z‖ ≤ Real.sqrt s := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hs', Real.sq_sqrt hs]
    exact (mul_le_mul_of_nonneg_left hz hs').trans_eq (by ring)
  apply Finset.sum_le_sum
  intro q _
  let x := fun i => (q.2 i).2
  have hdiam : 0 ≤ finiteVolumeJetDiameter Γ x := NNReal.coe_nonneg _
  have hstep : s / 2 ≤ s := half_le_self hs
  have hspatial : finiteVolumeJetBBFPositionWeight Γ κ (s / 2) x ≤
      finiteVolumeJetBBFPositionWeight Γ κ s x := by
    unfold finiteVolumeJetBBFPositionWeight
    gcongr
  dsimp only [scale, W, hmsosSampledFiniteMixed_spatialWeight, hmsosSampledFiniteMixedWeight]
  rw [← mul_sub, norm_mul, norm_pow]
  let f := 2 * (q.1.val + 1)
  let a := jetWordOrder (fun i => (q.2 i).1)
  change finiteVolumeJetBBFPositionWeight Γ κ (s / 2) x *
    (ρ ^ f * (Real.sqrt (s / 2)) ^ f * (s / 2) ^ a) * (‖z‖ ^ f * ‖K q - P q‖) ≤ _
  calc
    _ = finiteVolumeJetBBFPositionWeight Γ κ (s / 2) x *
        (ρ ^ f * (Real.sqrt (s / 2) * ‖z‖) ^ f * (s / 2) ^ a) * ‖K q - P q‖ := by
      rw [mul_pow]
      ring
    _ ≤ finiteVolumeJetBBFPositionWeight Γ κ s x *
        (ρ ^ f * (Real.sqrt s) ^ f * s ^ a) * ‖K q - P q‖ := by
      have hspatial₀ : 0 ≤ finiteVolumeJetBBFPositionWeight Γ κ s x := Real.exp_nonneg _
      gcongr

end TiltedIsing.Impl.Transfer

end
