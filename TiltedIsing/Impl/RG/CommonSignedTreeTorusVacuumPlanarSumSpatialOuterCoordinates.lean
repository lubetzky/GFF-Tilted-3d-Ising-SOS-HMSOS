-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterOrdinaryEnvelope
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowLimit
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation
import Mathlib.Tactic

/-! # The two outer inputs on a common finite exterior basis -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem vacuumPlanarSpatial_supportCoordinate
    [LinearOrder FieldOccurrence] (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence)
    (hS : FirstTreePhysicalSupport S)
    (Y : Algebra (firstTreeSupportWindowSize sites S)) :
    let d := firstTreeSupportWindowSize sites S
    (initialEndpoint_exteriorBasis.coord S)
      (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d) Y) =
        initialEndpoint_supportSign sites S *
          (monomialBasis d).coord (firstTreeWindowLabels sites d S) Y := by
  intro d
  let U := firstTreeWindowLabels sites d S
  have hU := firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hS)
  have hc := initialEndpoint_windowInteraction_coordinate sites d Y U
  rw [show U.image (firstTreeWindowOutput sites d) = S from hU] at hc
  simp only [Module.Basis.coord_apply]
  refine hc.trans ?_
  exact mul_comm _ _

/-- The ordinary input on the chosen finite pattern window, evaluated in
any containing exterior output window. Only the original input support is
restricted in the connected sum. -/
theorem vacuumPlanarSpatial_ordinaryWindow_eq_signedCoordinates
    [LinearOrder FieldOccurrence] {I : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData I C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (z : I) (S : Finset FieldOccurrence) (W : Finset HexVertex)
    (n : ℕ) (hS : S ⊆ firstTreeWindowSupport sites n) (hne : S.Nonempty) :
    vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W =
      ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        if ∀ v, firstTreePatchSupport (firstTreeCanonicalInputData L M (i.2 v)).2.2 ⊆ W then
          initialEndpoint_exteriorBasis.coord S
            (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n)
              (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z (fun _ => 1) 1
                (firstTreeWindowSite sites n) i))
        else 0 := by
  classical
  let d := firstTreeSupportWindowSize sites S
  have hp := firstTreeWindowSupport_physical sites n S hS
  have hdn : d ≤ n := firstTreeSupportWindowSize_le sites n S hS
  let j := Fin.castLE hdn
  let X (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (a : ℕ) :=
    firstStepFamilyCanonicalSourceSeriesTerm Q L M K z (fun _ => 1) 1
      (firstTreeWindowSite sites a) i
  have hproj (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
      ExteriorAlgebra.map (firstTreeOutputRestriction j) (X i n) = X i d :=
    firstStepFamilyCanonicalSourceSeriesTerm_restrict Q L M K z (fun _ => 1) 1 _ j i
  rw [vacuumPlanarOuterOrdinaryWindow, ite_eq_left hne, ← tsum_mul_left]
  apply tsum_congr
  intro i
  split_ifs with h
  · simp only [firstStepFamilySourceGlobalCoefficient, hp, ite_true,
      firstStepFamilySourceWindowCoefficient]
    rw [← vacuumPlanarSpatial_supportCoordinate sites S hp (X i d), ← hproj,
      initialEndpoint_windowInteraction_restrict sites sites j (Fin.castLE_injective hdn) (fun _ => rfl)]
    change initialEndpoint_exteriorBasis.repr _ S = initialEndpoint_exteriorBasis.repr _ S
    exact initialEndpoint_supportProjection_coordinate (firstTreeWindowSupport sites d) S
      (firstTreePhysicalSupport_subset_window sites S hp) _
  · exact mul_zero _

/-- Every positive source monomial in the marked input uses the same signed
exterior coordinates as the ordinary input on the same output window. -/
theorem vacuumPlanarSpatial_markedWindow_eq_signedCoordinates
    [LinearOrder FieldOccurrence] {I : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData I C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (z : I) (S : Finset FieldOccurrence) (W : Finset HexVertex)
    (n : ℕ) (hS : S ⊆ firstTreeWindowSupport sites n)
    (m : CoefficientRgFirstStepPlanarMultiIndex) (hm : m ≠ 0) :
    movingFirstStepMarkedWindowCoefficient Q K L M sites z S m W =
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        if ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (i.2 v)).2.2 ⊆ W then
          movingSourceTupleTaylor Q K.weights m i *
            movingSourceUnitSignedWindowCoefficient L M K z sites n i S
        else 0 := by
  classical
  let d := firstTreeSupportWindowSize sites S
  have hp := firstTreeWindowSupport_physical sites n S hS
  have hguard : ¬ (m = 0 ∨ ¬ FirstTreePhysicalSupport S) := by simp [hm, hp]
  rw [movingFirstStepMarkedWindowCoefficient, ite_eq_right hguard, ← tsum_mul_left]
  apply tsum_congr
  intro i
  split_ifs with h
  · rw [mul_left_comm, ← vacuumPlanarSpatial_supportCoordinate sites S hp]
    change movingSourceTupleTaylor Q K.weights m i *
      movingSourceUnitSignedWindowCoefficient L M K z sites d i S = _
    rw [movingSourceUnitSignedWindowCoefficient_independent L M K z sites sites d n i S
      (firstTreePhysicalSupport_subset_window sites S hp) hS]
  · exact mul_zero _

end TiltedIsing.Impl.RG.Packet3

