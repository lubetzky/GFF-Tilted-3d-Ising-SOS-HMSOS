-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.Impl.Reference.PlaneMarkedSuffixContraction
import TiltedIsing.Impl.Reference.PositionShellInstances
import Mathlib.Tactic

/-! # Ordinary change propagation on the common earlier calendar -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the native suffix of a prescribed plane prefix, one earlier-calendar
shell propagates the ordinary change at the seven-eighths rate. The preceding
entry supplies the common contacts needed for the centered difference. -/
theorem selectedPositionPlanePrescribedTrack_ordinaryDifference_succ_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
        (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (k : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U V : NativePositionWords base.2)
        (z z' : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)),
      let X := nativePositionPlanePrescribedTrack base D 0 U z
      let Y := nativePositionPlanePrescribedTrack base D 0 V z'
      let A := nativePositionTrackLabels base
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let M (j : ℕ) (m : Fin 2)
          (Z : ∀ l : (A j).1 m, VectorMeasure
            ((Fin ((A j).2.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        nativeJetPlaneFamilyMass ((A j).2.degree m) κ ρ (R j) (R j) ((A j).2.directions m) Z
      ‖nativeStepRatio D g (k+1)‖ ≤ 1/201 → ‖nativeStepRatio D g (k+2)‖ ≤ 1/201 →
      (z k).2.2 = (z' k).2.2 →
      (∃ a, z (k+1) = (nativeStepRatio D g (k+1), nativeDivisor D g (k+2), a) ∧
        z' (k+1) = z (k+1)) →
      (∀ m l p, ((A (k+1)).2.directions m l p).length ≤ 2) →
      (∀ m, M (k+1) m (X (k+1) m) < ⊤ ∧ M (k+1) m (Y (k+1) m) < ⊤) →
      let E := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R (k+1)) ((A (k+1)).2.directions 0 l) (X (k+1) 0 l))
        (nativePositionPlaneLabelMass κ ρ (R (k+1)) ((A (k+1)).2.directions 0 l) (Y (k+1) 0 l))
      ENNReal.ofReal θ * E ≤ 1/2 →
      320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E ≤ 1/100 →
      M (k+2) 0 (X (k+2) 0 - Y (k+2) 0) ≤
        ENNReal.ofReal (decay (7/8)) * M (k+1) 0 (X (k+1) 0 - Y (k+1) 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionPlaneOrdinaryShell_contract_of_commonContacts P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g base k D U V z z' X Y A R M hz hz' hContacts hEntry hDirs
    hMass E hAct hConnected
  obtain ⟨a, ha, ha'⟩ := hEntry
  have hRelevant (l : (A (k+1)).1 0)
      (hl : ¬ NativePositionIrrelevantLabel (A (k+1)).2 0 l) :
      X (k+1) 0 l = Y (k+1) 0 l := by
    change NativePositionShellLabel (A k).2 (C := NativePositionLocalLabel) 0 at l
    change ¬ NativePositionIrrelevantLabel
      (nativePositionShellWordLabels (A k).2 nativePositionLocalWordLabels) 0 l at hl
    cases l with
    | carry c p => exact (hl ((nativePositionCarryTrim (A k).2 c).irrelevant p)).elim
    | wick r p K hK b =>
      exact (hl ((K.trim (fun i => (A k).2.directions _ (p i))
        (nativePositionSourceDegree_le 0)).irrelevant b)).elim
    | contact c =>
      change nativePositionContactAtoms nativePositionLocalWordLabels (z k).2.2 0 c =
        nativePositionContactAtoms nativePositionLocalWordLabels (z' k).2.2 0 c
      rw [hContacts]
  have h := hStep κ ρ hκ hcap hρ hGram hUnary i g (k+1) hz hz'
    (A (k+1)).2 nativePositionLocalWordLabels (X (k+1)) (Y (k+1)) a hDirs
    (fun q => (hMass q).1) (fun q => (hMass q).2) hRelevant hAct hConnected
  have hR : R (k+2) = R (k+1) / 2 := by
    simp only [R, show k+2 = (k+1)+1 by omega, pow_succ, mul_inv_rev]
    ring
  have hX : X (k+2) = nativePositionShellRowsP (A (k+1)).2 nativePositionLocalWordLabels
      D g (k+1) (X (k+1)) a := by
    change nativePositionPlanePrescribedTrack base D 0 U z ((k+1)+1) = _
    rw [nativePositionPlanePrescribedTrack, ha]
    simp only [Nat.zero_add, Prod.fst, Prod.snd, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq]
    rfl
  have hY : Y (k+2) = nativePositionShellRowsP (A (k+1)).2 nativePositionLocalWordLabels
      D g (k+1) (Y (k+1)) a := by
    change nativePositionPlanePrescribedTrack base D 0 V z' ((k+1)+1) = _
    rw [nativePositionPlanePrescribedTrack, ha', ha]
    simp only [Nat.zero_add, Prod.fst, Prod.snd, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq]
    rfl
  dsimp only [M]
  rw [hR, hX, hY]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
