-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterOrdinaryEnvelope
import Mathlib.Tactic

/-! # Parity of the original finite outer window coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem vacuumPlanarSpatial_oddSupport_unbalanced
    [LinearOrder FieldOccurrence] (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence)
    (hp : FirstTreePhysicalSupport S) (hS : ¬ Even S.card) :
    let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    (U.filter (fun j => j.val < d)).card ≠ (U.filter (fun j => ¬ j.val < d)).card := by
  intro d U he
  have him := firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hp)
  have hc : U.card = S.card := (Finset.card_image_of_injective U
    (firstTreeWindowOutput_injective sites d)).symm.trans (congrArg Finset.card him)
  have hsum := U.card_filter_add_card_filter_not (fun j => j.val < d)
  exact hS ⟨(U.filter (fun j => ¬ j.val < d)).card, by rw [← hc, ← hsum, he]⟩

variable [LinearOrder FieldOccurrence] {I : Type*} {C : FirstStepFamilyConstants}
  {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}

/-- Odd output supports have zero coefficient in every original ordinary
finite pattern window. -/
theorem vacuumPlanarSpatial_ordinaryWindow_eq_zero_of_odd
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (K : FirstStepFamilyData I C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (z : I)
    (S : Finset FieldOccurrence) (W : Finset HexVertex) (hS : ¬ Even S.card) :
    vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W = 0 := by
  classical
  unfold vacuumPlanarOuterOrdinaryWindow
  have hrow (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
      firstStepFamilySourceGlobalCoefficient Q L M K z (fun _ => 1) 1 sites i S = 0 := by
    by_cases hp : FirstTreePhysicalSupport S
    · have hz := firstStepFamilyCanonicalSourceSeriesTerm_unbalanced Q K z L M (fun _ => 1) 1
        (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
        (vacuumPlanarSpatial_oddSupport_unbalanced sites S hp hS)
      simpa only [firstStepFamilySourceGlobalCoefficient, hp, ite_true,
        firstStepFamilySourceWindowCoefficient] using hz
    · simp only [firstStepFamilySourceGlobalCoefficient, ite_eq_right hp]
  simp only [hrow, ite_self, tsum_zero, mul_zero]

/-- The same parity cancellation holds from each marked tuple before any
sum over connected order or source multiplicity. -/
theorem vacuumPlanarSpatial_markedWindow_eq_zero_of_odd
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (K : FirstStepFamilyData I C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (z : I)
    (S : Finset FieldOccurrence) (W : Finset HexVertex) (hS : ¬ Even S.card)
    (m : CoefficientRgFirstStepPlanarMultiIndex) :
    movingFirstStepMarkedWindowCoefficient Q K L M sites z S m W = 0 := by
  classical
  unfold movingFirstStepMarkedWindowCoefficient
  split_ifs with hm
  · rfl
  · have hp : FirstTreePhysicalSupport S := by by_contra h; exact hm (Or.inr h)
    have hrow (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      vacuumPlanarSpatial_markedUnitTerm_unbalanced K z L M
        (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i
        (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
        (vacuumPlanarSpatial_oddSupport_unbalanced sites S hp hS)
    simp only [hrow, mul_zero, ite_self, tsum_zero]

end TiltedIsing.Impl.RG.Packet3

