-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterMarkedEnvelope
import Mathlib.Tactic

/-! # Translation invariance of the absolute outer marked coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Grassmann
open scoped ENNReal

private theorem vacuumPlanar_markedTuple_norm_translate
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (z : HexCoord)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :
    ‖movingFirstStepMarkedTuple Q K L T sites y (movingCombinedTupleTranslation z i)
        (S.image (firstBulkFieldTranslation z)) (movingMultiIndexShift z m)‖ =
      ‖movingFirstStepMarkedTuple Q K L T sites y i S m‖ := by
  classical
  let S' := S.image (firstBulkFieldTranslation z)
  let m' := movingMultiIndexShift z m
  let i' := movingCombinedTupleTranslation z i
  let sites' := firstBulkSitesTranslation z sites
  have hphys : FirstTreePhysicalSupport S' ↔ FirstTreePhysicalSupport S :=
    firstBulkPhysicalSupport_translate z S
  have hzero : m' = 0 ↔ m = 0 := movingMultiIndexShift_eq_zero z m
  by_cases h : m = 0 ∨ ¬ FirstTreePhysicalSupport S
  · change ‖movingFirstStepMarkedTuple Q K L T sites y i' S' m'‖ = _
    simp only [movingFirstStepMarkedTuple, hphys, hzero, ite_eq_left h]
  · have hm : m ≠ 0 := fun hz => h (.inl hz)
    have hS : FirstTreePhysicalSupport S := not_not.mp (fun hn => h (.inr hn))
    have hm' : m' ≠ 0 := fun hz => hm (hzero.mp hz)
    have hS' : FirstTreePhysicalSupport S' := hphys.mpr hS
    let d := firstTreeSupportWindowSize sites S
    have hd : firstTreeSupportWindowSize sites' S' = d := firstBulkSupportWindowSize_translate z sites S
    have hsite' : S' ⊆ firstTreeWindowSupport sites' d := by
      rw [← hd]
      exact firstTreePhysicalSupport_subset_window sites' S' hS'
    have hleft : movingFirstStepMarkedTuple Q K L T sites y i' S' m' =
        movingFirstStepMarkedTuple Q K L T sites' y i' S' m' := by
      simp only [movingFirstStepMarkedTuple, hm', hS', not_true_eq_false, or_self, ite_false]
      exact congrArg (movingSourceTupleTaylor Q K.weights m' i' * ·)
        (movingSourceUnitSignedWindowCoefficient_independent L T K y sites sites' _ _ i' S'
          (firstTreePhysicalSupport_subset_window sites S' hS')
          (firstTreePhysicalSupport_subset_window sites' S' hS'))
    rw [hleft, norm_movingFirstStepMarkedTuple_of_window Q K L T sites' y i' S' m' hm' d hsite',
      norm_movingFirstStepMarkedTuple_of_window Q K L T sites y i S m hm d
        (firstTreePhysicalSupport_subset_window sites S hS)]
    rw [show firstTreeWindowLabels sites' d S' = firstTreeWindowLabels sites d S from
      firstBulkWindowLabels_translate z sites d S]
    rw [show movingSourceTupleTaylor Q K.weights m' i' = movingSourceTupleTaylor Q K.weights m i from
      movingSourceTupleTaylor_translate Q K.weights z m i]
    rw [show movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites' d) i' =
      movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) i from
      movingFirstSourceUnitTerm_translate L T K y (firstTreeWindowSite sites d) z i]

/-- Translating every retained field and every mark preserves the
absolute outer budget before summing the cutoff-correction histories. -/
theorem vacuumPlanarOuterMarkedEnvelope_translate
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (z : HexCoord)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :
    vacuumPlanarOuterMarkedEnvelope Q K L T sites y
        (S.image (firstBulkFieldTranslation z)) (movingMultiIndexShift z m) =
      vacuumPlanarOuterMarkedEnvelope Q K L T sites y S m := by
  let f (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
    ENNReal.ofReal ‖movingFirstStepMarkedTuple Q K L T sites y i
      (S.image (firstBulkFieldTranslation z)) (movingMultiIndexShift z m)‖
  unfold vacuumPlanarOuterMarkedEnvelope
  change ((∑' i, f i).toReal : ℂ) = _
  rw [← (movingCombinedTupleTranslation z).tsum_eq f]
  congr 2
  exact tsum_congr (fun i => congrArg ENNReal.ofReal
    (vacuumPlanar_markedTuple_norm_translate Q K L T sites y z i S m))

end TiltedIsing.Impl.RG.Packet3

