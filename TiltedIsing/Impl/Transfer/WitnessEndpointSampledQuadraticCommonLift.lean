-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticMarkedMass
import Mathlib.Tactic

/-! # One lift of the full marked word for the quadratic forcing sum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed sum of all creation contributions
admits one shortest lift in each original word slot. The resulting first
moment at the shell scale obeys the same bound as the sum of the creation
masses. The lift is fixed before all retained selections and profiles.
The estimate is uniform over all anchored insertion supports. -/
theorem witnessEndpoint_sampledQuadraticCommonLift_le_of_prefixMass
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun a => (O.referenceNormalization (a + 1) : ℂ) / (O.referenceNormalization a : ℂ)) H lo P)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {n : ℕ} (κ q : ℝ) (hκ : 0 < κ) (hSpatial : P.κ / 16 ≤ κ / 8) (hq : 0 ≤ q)
    (anchor : Q[Γ]) (marked : ℕ → FiniteVolumeBBFSiteWordIndex Γ n → ℂ) (j : ℕ) :
    let I := FiniteVolumeBBFSiteWordIndex Γ n
    let s := infraredScale D.shell
    let row (i : I) := finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2
    let W k (i : I) := witnessEndpointSampledRetainedAnchorWeight Γ κ P.ρ (s k) anchor (i.1.val + 2) (row i)
    (∀ k ≤ j, (∑ i, W k i * ‖marked k i‖) ≤ q * (7 / 3 : ℝ) ^ k) →
    let rate := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    ∃ (lift : (i : I) → Fin (i.1.val + 2) → ℤ × ℤ) (d : I → ℝ),
      (∀ i, 0 ≤ d i) ∧
      (∀ i u, (lift i u : Q[Γ]) = (row i u).2 - anchor) ∧
      (∀ i u, ‖rgIntegerDisplacement (lift i u)‖ = finiteVolumeJetDistance Γ ((row i u).2 - anchor)) ∧
      (∀ i u, momentumNorm (rgIntegerDisplacement (lift i u)) ≤ d i) ∧
      (∑ i, (P.ρ * Real.sqrt (s j)) ^ (i.1.val + 2) *
        (s j) ^ (∑ u, (row i u).1.2.order) * ‖marked j i‖ *
          (s j * d i * Real.exp ((P.κ / 16) * Real.sqrt (s j * d i)))) ≤
        (256 / κ ^ 2) * (3 * D.shell.dStar.val ^ 2 * q) *
          (rate / (rate - 1 / 2)) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  intro I s row W hprefix rate
  have hρ : 0 < P.ρ := zero_lt_one.trans_le P.rho_ge_one
  have hs : 0 ≤ s j := (div_pos D.shell.dStar.property (by positivity)).le
  obtain ⟨born, v, d, hdecomp, hproj, hdist, hd, hv, hmass⟩ :=
    witnessEndpoint_sampledQuadraticMarkedMass_le_of_prefixMass O H lo P hbudget Γ κ P.ρ q
      hκ hρ hq anchor marked j hprefix
  let t (a : ℕ) : ℂ := Real.sqrt (O.referenceNormalization a / O.referenceNormalization (a + 1))
  let carried (k : Fin (j + 1)) (i : I) :=
    (∏ a ∈ Finset.Ico k.val j, t a) ^ (i.1.val + 2) * born k.val i
  let gain (a r : ℝ) := s j * r * Real.exp (a * Real.sqrt (s j * r))
  have hgain {a a' r r' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hr : 0 ≤ r) (hrr : r ≤ r') :
      gain a r ≤ gain a' r' := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrr hs)
      (Real.exp_le_exp.mpr (mul_le_mul haa (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrr hs))
        (Real.sqrt_nonneg _) (ha.trans haa))) (Real.exp_pos _).le
      (mul_nonneg hs (hr.trans hrr))
  have hmin (i : I) : ∃ k : Fin (j + 1), ∀ k', d k i ≤ d k' i := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun k => d k i) Finset.univ_nonempty
    exact ⟨k, fun k' => hk k' (Finset.mem_univ k')⟩
  choose k hk using hmin
  let eng (i : I) :=
    (P.ρ * Real.sqrt (s j)) ^ (i.1.val + 2) * (s j) ^ (∑ u, (row i u).1.2.order)
  refine ⟨fun i => v (k i) i, fun i => d (k i) i, fun i => hd (k i) i,
    fun i => hproj (k i) i, fun i => hdist (k i) i, fun i => hv (k i) i, ?_⟩
  have hrpow : rate ^ j = (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) :=
    (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(3 / 4 : ℝ)) j).symm
  rw [← hrpow]
  refine le_trans ?_ hmass
  change (∑ i, eng i * ‖marked j i‖ * gain (P.κ / 16) (d (k i) i)) ≤
    ∑ a : Fin (j + 1), ∑ i, eng i * ‖carried a i‖ * gain (κ / 8) (d a i)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have he : 0 ≤ eng i := by dsimp only [eng]; positivity
  have hgi : 0 ≤ gain (P.κ / 16) (d (k i) i) :=
    mul_nonneg (mul_nonneg hs (hd (k i) i)) (Real.exp_pos _).le
  calc
    _ ≤ eng i * (∑ a : Fin (j + 1), ‖carried a i‖) * gain (P.κ / 16) (d (k i) i) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ he) hgi
      rw [hdecomp i]
      exact norm_sum_le _ _
    _ ≤ _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left
          (hgain (by linarith [P.κ_pos]) hSpatial (hd (k i) i) (hk i a))
          (mul_nonneg he (norm_nonneg _))

end TiltedIsing.Impl.Transfer
