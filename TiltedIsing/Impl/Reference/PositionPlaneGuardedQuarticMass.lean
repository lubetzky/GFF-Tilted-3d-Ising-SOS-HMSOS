-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlanePureSeed
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Joint ordinary activity of the prepared and pure plane tracks -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Both ordinary plane tracks satisfy the mass budget through the given
depth using only quartics and ratios up to that depth. -/
theorem selectedPositionPlaneTracks_mass_le_of_seed_and_quarticPrefix
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
      ∀ Q C : ℝ, 0 ≤ Q → 0 ≤ C → ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let base := nativePositionOrdinaryTrackSeedLabels
        let labels (j : ℕ) := (nativePositionTrackLabels base j).2
        let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
        let Y := nativePositionPlaneTrack base D g w 0 seed
        let V := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
        let mass (j : ℕ) (U : NativePositionWords (labels j)) :=
          nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j) ((labels j).directions 0) (U 0)
        ‖g‖ < d → (∀ k ≤ j, ‖nativeStepRatio D g k‖ ≤ 1/201) →
        (∀ k ≤ j, ‖packet7C3ComplexQuartic D k g‖ ≤ Q * ‖g‖) →
        nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (seed 0) ≤
          ENNReal.ofReal (C * ‖g‖) →
        mass j (Y j) + mass j (V j) ≤ ENNReal.ofReal (B * ‖g‖) := by
  obtain ⟨_, Γ, κ₀, _, hΓ, hκ₀, hTrack⟩ :=
    selectedPositionPlaneTrack_ordinaryRemainder_le_upTo P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ hTrim Q C hQ hC
  let Q' := Q / s.val^2
  let B₀ := max C (ρ^4 * Q')
  have hQ' : 0 ≤ Q' := by dsimp [Q']; positivity
  obtain ⟨A, d, hA, hd, hT⟩ :=
    hTrack κ hκ hcap ρ hρ hρΓ hTrim Q' B₀ hQ' (hC.trans (le_max_left ..))
  refine ⟨4*A, d, by positivity, hd, ?_⟩
  intro i g w seed j D base labels R Y V mass hg hz hq hSeed
  have hBase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hDiv k (hk : k < j) : ‖((packet7C3NativeOrdinaryHistory D g).normalization (0+k))⁻¹‖ ≤ 17/16 := by
    rw [packet7C3NativeOrdinaryHistory_normalization_eq, nativeDivisor_eq_one_add_stepRatio, Nat.zero_add]
    exact norm_inv_one_add_le_of_small ((hz (k+1) (by omega)).trans (by norm_num))
  have hQG k (hk : k < j) : ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (0+k+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q' * ‖g‖ :=
    selected_quartic_div_sqrtDisc_sq_le P i hQ _ (hq _ (by omega))
  have hStep (u : NativePositionWords base.2)
      (hu : nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (u 0) ≤
        ENNReal.ofReal (B₀ * ‖g‖)) :
      mass j (nativePositionPlaneTrack base D g w 0 u j) ≤ ENNReal.ofReal (2 * (A * ‖g‖)) := by
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at hu
    have hI := le_self_add.trans hu
    have hRel := le_add_self.trans hu
    have h := hT i g w 0 base u j hg hBase
      (fun k hk => (hz (0+k) (by omega)).trans (by norm_num)) hDiv hQG
      (by simpa only [pow_zero, inv_one] using hI)
      (by simpa only [pow_zero, inv_one] using hRel) j le_rfl
    change nativeJetPlaneFamilyMass _ κ ρ _ _ _ _ ≤ _
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    simp only [Nat.zero_add] at h
    exact (add_le_add h.1 h.2).trans (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  have hY := hStep seed (hSeed.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg g))))
  have hPure : nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0)
      (nativePositionPlanePureQuarticSeed D g 0) ≤ ENNReal.ofReal (B₀ * ‖g‖) := by
    rw [nativePositionPlanePureQuarticSeed_mass, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact ((mul_le_mul_of_nonneg_left (selected_quartic_div_sqrtDisc_sq_le P i hQ 0 (hq 0 (Nat.zero_le j)))
      (by positivity)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg g))
  exact (add_le_add hY (hStep _ hPure)).trans (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

end TiltedIsing.Impl.Reference.Packet7R1
