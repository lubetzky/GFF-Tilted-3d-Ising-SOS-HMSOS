-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneAlignedPrefixMass
public import TiltedIsing.Impl.Reference.PlaneMixedPrefixMass
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Uniform ordinary activity of the aligned chronological mixtures -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- With the working degree reserve and the budgets of the native ordinary
track, all mixtures used by the chronological telescope have ordinary
mass bounded by a single multiple of the coupling. -/
theorem selectedPositionPlaneAlignedMixedPrefix_ordinaryMass_le_of_nativeMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B : ℝ, 0 ≤ Q → 0 ≤ B → ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let native := nativePositionPlaneTrack base D g w 0 seed
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let nativeMass (k : ℕ) (m : Fin 2) :=
        let L := (nativePositionTrackLabels base k).2
        nativeJetPlaneFamilyMass (L.degree m) κ ρ (R k) (R k) (L.directions m) (native k m)
      ‖g‖ < d → (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ k, ‖packet7C3ComplexQuartic D k g‖ ≤ Q*‖g‖) →
      (∀ k, nativeMass k 0 ≤ ENNReal.ofReal (B * ‖g‖) ∧ nativeMass k 1 < ⊤) →
      let cut := nativePositionTrackLabels base 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
        ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let start := nativePositionPlaneWords_half common.2
        (nativePositionSumWords (0 : NativePositionWords base.2) (native 1))
      let entry (k : ℕ) := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let mixed (h : ℕ) := nativePositionPlanePrescribedTrack common D 0 start
        (fun k => if k < h then entry (k+1) else entry k)
      ∀ h k,
        let L := (nativePositionTrackLabels common k).2
        nativeJetPlaneFamilyMass (L.degree 0) κ ρ (R k) (R k) (L.directions 0)
          (mixed h k 0) ≤ ENNReal.ofReal (A * ‖g‖) := by
  obtain ⟨Γ, κm, hΓ, hκm, hMixed⟩ := selectedPositionPlaneMixedPrefix_ordinaryMass_le P
  obtain ⟨κa, hκa, hAlign⟩ := selectedPositionPlaneAlignedPrefix_ordinaryMass_eq_of_inputMass P
  refine ⟨Γ, min κm κa, hΓ, lt_min hκm hκa, ?_⟩
  intro κ ρ hκ hcap hρ hGram hTrim Q B hQ hB
  obtain ⟨A, d, hA, hd, hBound⟩ := hMixed κ ρ hκ (hcap.trans (min_le_left ..))
    hρ hGram hTrim (Q / s.val^2) B (by positivity) hB
  refine ⟨A, d, hA, hd, ?_⟩
  intro i g w seed D base native R nativeMass hg hz hQuartic hMass cut common start entry mixed h k L
  have hDirs : ∀ m l p, (base.2.directions m l p).length ≤ 2 := fun _ _ _ => Nat.zero_le _
  have hCommonDirs : ∀ m l p, (common.2.directions m l p).length ≤ 2 := by
    intro m l p
    cases l with
    | inl l => exact hDirs m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs 1 m l p
  have hNorm (j : ℕ) : ‖((packet7C3NativeOrdinaryHistory D g).normalization j)⁻¹‖ ≤ 17/16 := by
    rw [packet7C3NativeOrdinaryHistory_normalization_eq, nativeDivisor_eq_one_add_stepRatio]
    exact norm_inv_one_add_le_of_small ((hz (j+1)).trans (by norm_num))
  have hFin (j : ℕ) (m : Fin 2) : nativeMass j m < ⊤ := by
    fin_cases m
    · exact (hMass j).1.trans_lt ENNReal.ofReal_lt_top
    · exact (hMass j).2
  apply hBound i g w common start (fun j => entry (j+1)) hg hCommonDirs
    (fun j => (hz j).trans (by norm_num)) hNorm
    (fun j => selected_quartic_div_sqrtDisc_sq_le P i hQ (j+1) (hQuartic (j+1))) _ h k
  intro n
  have halign := hAlign i g w base seed κ ρ n hκ (hcap.trans (min_le_right ..)) hρ
    (fun j _ => (hz j).trans (by norm_num)) hDirs (fun j _ m => hFin (j+1) m)
  exact halign.le.trans (hMass (n+1)).1

end TiltedIsing.Impl.Reference.Packet7R1
