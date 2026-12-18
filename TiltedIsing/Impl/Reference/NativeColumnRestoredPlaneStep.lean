-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellCarrier
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Finite plane mass for the restored marked successor -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The plane successor has finite incoming mass at the next depth for any
finite local contact family, including the restored Taylor contacts. -/
theorem selectedPositionPlaneColumn_restored_mass_lt_top_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (V : NativePositionPlaneWords labels κ ρ R)
        (contacts : ∀ m, NativePositionLocalLabel m → ℂ),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ENNReal.ofReal θ * nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (V 0).val ≤ 1/2 →
      let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
        (fun m => (V m).val) contacts
      nativeJetPlaneFamilyMass (next.degree 1) κ ρ (R/2) (R/2) (next.directions 1) (rows 1) < ⊤ := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneShell_sourceRemainder_step P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz hd κ ρ hκ hcap hρ hGram I labels V contacts hDirs hActivity next rows
  let U : NativePositionWords labels := fun m => (V m).val
  have hR : 0 < R := by dsimp only [R]; positivity
  have hWin (m : Fin 2) :
      ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m l).variation) < ⊤ := by
    apply nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρ hR
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact (V m).property
  change ENNReal.ofReal θ * nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
    (labels.directions 0) (U 0) ≤ 1/2 at hActivity
  rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at hActivity
  change nativeJetPlaneFamilyMass (next.degree 1) κ ρ (R/2) (R/2) (next.directions 1)
    (nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U contacts 1) < ⊤
  rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
  obtain ⟨hI, _, hL⟩ := hStep i g j hz hd κ hκ hcap ρ hρ hGram labels U
    contacts hDirs hWin hActivity
  have hM : nativePositionPlaneIrrelevantMass labels κ ρ R 1 U +
      nativePositionPlaneRelevantMass labels κ ρ R 1 U < ⊤ := by
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact (V 1).property
  have hE : nativePositionPlaneIrrelevantMass labels κ ρ R 0 U +
      nativePositionPlaneRelevantMass labels κ ρ R 0 U < ⊤ := by
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact (V 0).property
  have hX := le_self_add.trans_lt hM
  have hY := le_add_self.trans_lt hM
  refine ENNReal.add_lt_top.mpr ⟨hI.trans_lt ?_, hL.trans_lt ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num)) hX,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hY⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM⟩,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) hM) hE⟩
  · exact nativePositionContactAtoms_plane_mass_lt_top nativePositionLocalWordLabels
      contacts 1 κ ρ (R/2)

end TiltedIsing.Impl.Reference.Packet7R1
