-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthSuffixMass
import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Joining the source path across the chronological cut -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- If the cut follows the birth, the marked mass of the mixed column
inherits the shifted source-path budget up to the cut. The native suffix
preserves that budget at all later observation depths. -/
theorem selectedPositionPlaneMixedBirth_markedMass_le_of_shiftedSourcePath
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2) (w : ℤˣ) (χ : Bool) (t h : ℕ) (a : ℂ),
      let D := packet7C3SelectedChart P i
      let entry (k : ℕ) := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let mixed (k : ℕ) := if k < h then entry (k+1) else entry k
      let L := nativePositionTrackLabels base
      let Y := nativePositionPlaneBirthTrackOn L D χ t
        (nativePositionPlanePrescribedTrack base D 0 seed mixed) (fun k => (mixed k).1) a
      let Z := nativePositionPlaneBirthTrackOn L D χ t
        (nativePositionPlanePrescribedTrack base D 0 seed (fun k => entry (k+1)))
        (fun k => nativeStepRatio D g (k+1)) a
      let B := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let mass (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass ((B k).2.degree q) κ ρ (R k) (R k) ((B k).2.directions q)
      t < h → (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ k q l p, ((B k).2.directions q l p).length ≤ 2) →
      (∀ k, mass k 0 (Y k 0) < ⊤ ∧ ENNReal.ofReal θ * mass k 0 (Y k 0) ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          mass k 0 (Y k 0) ≤ 1/100) →
      ∀ M : ℝ≥0∞, M < ⊤ →
      (∀ k ≤ h-t, mass k 1 (Z k 1) ≤ ENNReal.ofReal (decay (1/8))^k * M) →
      ∀ n, mass n 1 (Y n 1) ≤ ENNReal.ofReal (decay (1/8))^n * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSuffix⟩ :=
    selectedPositionPlaneBirthTrackOn_markedSuffixMass_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g base seed w χ t h a D entry mixed L Y Z B R mass ht hz
    hDirs hAct M hM hShift n
  have hPrefix (k : ℕ) (hk : k ≤ h-t) : Y k = Z k := by
    apply nativePositionPlaneBirthTrackOn_congr_prefix
    · intro q hq
      apply congrArg (fun V : NativePositionWords (L (t+q)).2 => V 0)
      apply nativePositionPlanePrescribedTrack_congr_prefix
      intro p hp
      exact ite_eq_left (by omega)
    · intro p hp
      exact congrArg Prod.fst (ite_eq_left (show t+p < h by omega))
  by_cases hn : n ≤ h-t
  · rw [hPrefix n hn]
    exact hShift n hn
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hn)
  have hCut : mass (h-t) 1 (Y (h-t) 1) < ⊤ := by
    rw [hPrefix _ le_rfl]
    exact (hShift _ le_rfl).trans_lt (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hM)
  have hMemory := hSuffix κ ρ hκ hcap hρ hGram hUnary i g L χ t (h-t) v
    (nativePositionPlanePrescribedTrack base D 0 seed mixed) (fun k => (mixed k).1) a
    (by omega) hCut
    (fun k hk _ => ⟨congrArg Prod.fst (ite_eq_right (show ¬ t+k < h by omega)), hz _⟩)
    (fun k _ _ => hDirs k) (fun k _ _ => hAct k)
  have hRate : ENNReal.ofReal (decay (7/8)) ≤ ENNReal.ofReal (decay (1/8)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num : -(7/8 : ℝ) ≤ -(1/8 : ℝ)))
  refine hMemory.trans ?_
  change ENNReal.ofReal (decay (7/8))^v * mass (h-t) 1 (Y (h-t) 1) ≤ _
  rw [hPrefix _ le_rfl]
  calc
    _ ≤ ENNReal.ofReal (decay (1/8))^v * (ENNReal.ofReal (decay (1/8))^(h-t) * M) :=
      mul_le_mul' (pow_le_pow_left' hRate _) (hShift _ le_rfl)
    _ = _ := by rw [pow_add]; ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
