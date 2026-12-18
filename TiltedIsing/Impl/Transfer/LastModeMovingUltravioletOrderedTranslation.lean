-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
import TiltedIsing.Impl.RG.BulkFirstStepKernelTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection

/-! # Translation of the moving planar coefficient in output order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann

variable {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
variable {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
variable {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}

/-- Translate the inputs and physical output support of a single moving planar
tuple. The coefficient in the fixed exterior basis acquires the sign of the
induced permutation of that support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarSignedGlobalCoefficient_translate
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (sites : ℕ ≃ HexCoord) (a : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (U : Finset FieldOccurrence) (hU : FirstTreePhysicalSupport U) :
    movingFirstStepSignedGlobalCoefficient Q L M D member c sites
        (firstBulkTupleTranslation a i) (U.image (firstBulkFieldTranslation a)) =
      movingFirstStepSignedGlobalCoefficient Q L M D member c sites i U *
        initialEndpoint_transportSign (firstBulkFieldTranslation a) U := by
  classical
  rw [movingFirstStepSignedGlobalCoefficient_independent Q L M D member c sites
    (firstBulkSitesTranslation a sites) (firstBulkTupleTranslation a i)]
  let W := U.image (firstBulkFieldTranslation a)
  let s := firstBulkSitesTranslation a sites
  let d := firstTreeSupportWindowSize sites U
  have hW : FirstTreePhysicalSupport W := (firstBulkPhysicalSupport_translate a U).2 hU
  have hd : firstTreeSupportWindowSize s W = d := firstBulkSupportWindowSize_translate a sites U
  rw [movingFirstStepSignedGlobalCoefficient, ite_eq_left hW,
    movingFirstStepSignedGlobalCoefficient, ite_eq_left hU, hd]
  have hcoord (σ : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) (j : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
      (hS : S ⊆ firstTreeWindowSupport σ d) :
      movingFirstStepSignedWindowCoefficient Q L M D member c σ d j S =
        (monomialBasis d).repr
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c (firstTreeWindowSite σ d) j)
          (firstTreeWindowLabels σ d S) *
        initialEndpoint_orderingSign (initialEndpoint_windowTuple σ d (firstTreeWindowLabels σ d S)) := by
    have h := initialEndpoint_windowInteraction_coordinate σ d
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c (firstTreeWindowSite σ d) j)
      (firstTreeWindowLabels σ d S)
    rw [firstTreeWindowLabels_image σ d S hS] at h
    exact h
  have hwindow := firstTreePhysicalSupport_subset_window s W hW
  rw [hd] at hwindow
  rw [hcoord s W _ hwindow, hcoord sites U _ (firstTreePhysicalSupport_subset_window sites U hU)]
  have hsign := initialEndpoint_supportSign_translate sites a U hU
  unfold initialEndpoint_supportSign at hsign
  rw [hd] at hsign
  rw [hsign, firstBulkWindowLabels_translate]
  have hterm := firstStepFamilyCanonicalSeriesTerm_translate Q L L M M D member (fun _ => 1) c
    (firstTreeWindowSite sites d) a i
  change firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c
    (firstTreeWindowSite s d) (firstBulkTupleTranslation a i) = _ at hterm
  rw [hterm, mul_assoc]

/-- The moving planar tuple coefficient read in the order of an injective
physical output word is invariant under common translation. The ordering
sign cancels the exterior-basis transport sign, and repeated generators give zero (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedCoefficient_translate
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (sites : ℕ ≃ HexCoord) (a : HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    {n : ℕ} (v : Fin n → FieldOccurrence)
    (hU : FirstTreePhysicalSupport (Finset.univ.image v)) :
    let v' := firstBulkFieldTranslation a ∘ v
    initialEndpoint_orderingSign v' *
        movingFirstStepSignedGlobalCoefficient Q L M D member c sites
          (firstBulkTupleTranslation a i) (Finset.univ.image v') =
      initialEndpoint_orderingSign v *
        movingFirstStepSignedGlobalCoefficient Q L M D member c sites i (Finset.univ.image v) := by
  classical
  intro v'
  by_cases hv : Function.Injective v
  · rw [initialEndpoint_orderingSign_transport _ v hv,
      show Finset.univ.image v' = (Finset.univ.image v).image (firstBulkFieldTranslation a) from
        Finset.image_image.symm,
      lastMode_movingPlanarSignedGlobalCoefficient_translate Q L M D member c sites a i _ hU]
    let s := initialEndpoint_transportSign (firstBulkFieldTranslation a) (Finset.univ.image v)
    calc
      _ = (initialEndpoint_orderingSign v *
        movingFirstStepSignedGlobalCoefficient Q L M D member c sites i (Finset.univ.image v)) *
        (s * s) := by
          dsimp only [s]
          ac_rfl
      _ = _ := by rw [show s * s = 1 from initialEndpoint_transportSign_sq _ _, mul_one]
  · have hz (u : Fin n → FieldOccurrence) (hu : ¬ Function.Injective u) :
        initialEndpoint_orderingSign u = 0 := by
      simpa only [initialEndpoint_orderedSupport, mul_one] using
        initialEndpoint_orderedSupport_repeated (fun _ => 1) u hu
    rw [hz v hv, hz v' (fun h => hv (Function.Injective.of_comp h)), zero_mul, zero_mul]

end TiltedIsing.Impl.Transfer
