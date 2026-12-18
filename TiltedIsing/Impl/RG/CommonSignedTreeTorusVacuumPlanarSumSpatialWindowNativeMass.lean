-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberSpatialMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOuterInput
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeCutoff
import Mathlib.Tactic

/-! # Selected native finite readout through source degree two -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarSpatialWindowNativeMassRing (m : ℕ) :
    IsTopologicalRing (Algebra m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra m) inferInstance

/-- A kernel restricted to a section is unchanged by applying that restriction again. -/
theorem vacuumPlanarSpatial_restrict_restrict (V : Finset Pt) (U : SourceWord → Raw) :
    vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialRestrict V U) = vacuumPlanarSpatialRestrict V U := by
  funext w n a x
  by_cases hx : ∀ j, x j ∈ V
  · simp only [vacuumPlanarSpatialRestrict, ite_eq_left hx]
  · simp only [vacuumPlanarSpatialRestrict, ite_eq_right hx]

/-- The corrected section preserves the full exterior degree cutoff of the outer input. -/
theorem vacuumPlanarSpatial_sectionOuter_cutoff
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (gc : JetKernelOneStepPairingData p) (V : Finset Pt) (cut : ℕ)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (J : JetKernel p) (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    (w : SourceWord) (n : ℕ) (a₀ : Fin n → JetLeg) (x : Fin n → Pt) (hn : n > 2*cut) :
    let U := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U)) w n a₀ x = 0 := by
  intro U
  have h := lt_of_le_of_lt hcut hn
  exact vacuumPlanarSpatial_restrictedOrderedField_eq_zero_of_cutoff gc V
    (vacuumPlanarSpatialRestrict V U) w h a₀ x
    (vacuumPlanarSpatial_restrictedOuter_eq_zero_of_card_lt ordinary marked a c ρ hρ hw J V w n h a₀ x)

/-- The joint activity bound supplies absolute row mass at the
prescribed relative image on every corrected section. -/
theorem vacuumPlanarSpatial_selectedNativeImage_summable
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (U B : SourceWord → Raw) (T : RGTorusShape) (e : CoefficientRgEdge)
    (hMass : VacuumPlanarExpandedActivityMass gc g B T e)
    (hdom : ∀ w n α x, ‖U w n α x‖ ≤ ‖B w n α x‖)
    (γ : torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) := [e,(repeatedSourceImageEquiv Γ e γ).val]
    let U' := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    Summable (fun i : BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g U' (word γ) i‖) := by
  intro Γ word U'
  let a (j : Γ × BulkVacuumRowIndex 2) := ‖bulkVacuumBBFRow g U' (word j.1) j.2‖
  have ha : Summable a :=
    vacuumPlanar_memberSpatialTwoMark_summable_of_expandedMass gc g U B T e V hdom hMass
  exact Summable.prod_factor (f := a) ha γ

end TiltedIsing.Impl.RG.Packet3

