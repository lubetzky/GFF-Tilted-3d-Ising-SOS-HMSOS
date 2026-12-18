-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1SlopeLocal
public import TiltedIsing.Impl.Reference.W4FirstShellAnalyticData
public import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
import Mathlib.Tactic

/-! # Depth-zero data for the selected ordinary seed -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {x : ℝ // 0 < x}}

/-- The selected ordinary seed has the depth-zero plane-symbol invariant. The independent
mass, neutrality, and size inputs are available from the seed-data producers named below. -/
theorem selectedOrdinaryUVSeed_depthZeroInvariant
    (P : VacuumPacketOneMember W support s b) (supportPos : 0 < support)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (i : W.weights × DressedSourceParameter s.val b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧ ∀ g : ℂ, ‖g‖ < R →
        PlaneLeafSymbolInv (packet7C3SelectedChart P i)
          (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0) 0
          (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
          (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0) := by
  obtain ⟨S, hS, hB1⟩ := packet7W4_B1_small support ρ supportPos hρ
  refine ⟨S, hS, ?_⟩
  intro i hsmallMember
  obtain ⟨R₀, hR₀, hInv⟩ := hB1 W s b P hsmallMember
  exact ⟨R₀, hR₀, fun g hg => hInv i g (le_of_lt hg)⟩

/-- The depth-zero invariant is uniform on the same coupling disc as the finite mass,
neutrality, and size data used by the ordinary-history prefix step. -/
theorem selectedOrdinaryUVSeed_depthZeroData
    (P : VacuumPacketOneMember W support s b) (supportPos : 0 < support)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (i : W.weights × DressedSourceParameter s.val b), s.val ≤ S →
      ∃ R κ : ℝ, 0 < R ∧ 0 < κ ∧ ∀ g : ℂ, ‖g‖ < R →
        PlaneLeafSymbolInv (packet7C3SelectedChart P i)
          (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0) 0
          (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) n : ℂ))
          (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0) ∧
        PlaneRowsNeutral (packet7C3SelectedChart P i)
          nativePositionOrdinaryTrackSeedLabels.2 (selectedOrdinaryUVSeedWords P i g) ∧
        nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          κ (2 * planeSizeConst support ^ 2) 1 1
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0) < ⊤ ∧
        PlaneLabelSizeData (packet7C3SelectedChart P i)
          (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
          (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
          (selectedOrdinaryUVSeedWords P i g 0)
          (2 * infraredScale (packet7C3SelectedChart P i).shell 0) := by
  obtain ⟨S, hS, hB1⟩ := packet7W4_B1_small support ρ supportPos hρ
  obtain ⟨κ₀, d, hκ₀, hd, hMass⟩ := selectedSeedWords_planeMass_lt_top P
    (2 * planeSizeConst support ^ 2) (by
      have hc := one_le_planeSizeConst support
      have hc' : 0 ≤ planeSizeConst support := le_trans (by norm_num) hc
      nlinarith [sq_nonneg (planeSizeConst support - 1)])
  refine ⟨S, hS, ?_⟩
  intro i hsmallMember
  obtain ⟨R₀, hR₀, hInv⟩ := hB1 W s b P hsmallMember
  refine ⟨min R₀ d, κ₀ / 2, lt_min hR₀ hd, half_pos hκ₀, ?_⟩
  intro g hg
  have hg₀ : ‖g‖ < R₀ := hg.trans_le (min_le_left _ _)
  have hgd : ‖g‖ < d := hg.trans_le (min_le_right _ _)
  have hκ : κ₀ / 2 ≤ κ₀ := by linarith
  have hmass := hMass i g hgd (κ₀ / 2) (half_pos hκ₀) hκ
  have hsize := selectedSeedWords_sizeData_of_mass P i g (half_pos hκ₀)
    hmass.1 hmass.2
  exact ⟨hInv i g (le_of_lt hg₀), selectedOrdinaryUVSeedWords_planeRowsNeutral P i g,
    hmass.1, hsize.1⟩

/-- The calibrated marked contact has the stated scalar mass. -/
theorem selectedMarkedUVPositionSeed_contact_mass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) :
    (selectedMarkedUVPositionSeed D g w 1 (Sum.inl ())) Set.univ =
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
        ((((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹) := by
  rw [selectedMarkedUVPositionSeed_contact]
  exact VectorMeasure.dirac_apply_of_mem MeasurableSet.univ
    (Set.mem_univ (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ))

end TiltedIsing.Impl.Reference.Packet7R1
