-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedOrder
import Mathlib.Tactic

/-! # The nonempty labelled outer subwords on the finite jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarMarkedSectionRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarMarkedSectionSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The Taylor polynomial at a single connected order for nonempty
labelled source slots, with the original children supported in the
finite pattern window. The connected factorial is in the unit term. -/
@[expose] noncomputable def vacuumPlanarSpatial_markedOuterOrder
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) (d : ℕ)
    {J : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → J) (r : ℕ) : Algebra d :=
  ∑' a : Fin (r+1) → FirstSourceCombinedInput,
    if ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (a v)).2.2 ⊆
        W.image firstTreePatchVertexEquiv then
      coefficientRgSourceTaylorReadout (fun A : CoefficientRgFiniteSource J =>
        ∏ v, movingFirstSourceCoefficient Q K.weights J A (a v)) e •
        movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d) ⟨r,a⟩
    else 0

private theorem vacuumPlanarSpatial_markedOuterOrder_summable
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) (d : ℕ)
    {J : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → J) (r : ℕ) :
    Summable (fun a : Fin (r+1) → FirstSourceCombinedInput =>
      if ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (a v)).2.2 ⊆
          W.image firstTreePatchVertexEquiv then
        coefficientRgSourceTaylorReadout (fun A : CoefficientRgFiniteSource J =>
          ∏ v, movingFirstSourceCoefficient Q K.weights J A (a v)) e •
          movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d) ⟨r,a⟩
      else 0) := by
  classical
  let Fits (a : FirstSourceCombinedInput) :=
    firstTreePatchSupport (firstSourceCombinedData L M a).2.2 ⊆ W.image firstTreePatchVertexEquiv
  let Allowed : Set (Fin (r+1) → FirstSourceCombinedInput) := {a | ∀ v, Fits (a v)}
  letI supportedFinite : Finite {a : FirstSourceCombinedInput // Fits a} :=
    vacuumPlanarSpatial_outerSupported_finite L M W
  have hA : Allowed.Finite := (Set.finite_range
    (fun a : Fin (r+1) → {a : FirstSourceCombinedInput // Fits a} => fun v => (a v).val)).subset
    (fun a ha => ⟨fun v => ⟨a v, ha v⟩, rfl⟩)
  apply summable_of_ne_finset_zero (s := hA.toFinset)
  intro a ha
  exact ite_eq_right (fun h => ha (hA.mem_toFinset.mpr h))

/-- For every nonempty subword, the projected marked outer orders sum
to the ordered exterior polynomial of the selected marked input on
the retained jet section, including repeated labels. -/
theorem vacuumPlanarSpatial_outerMarked_hasSum_polynomial_of_doubleSummable
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) (d : ℕ) (V : Finset Pt) {m : ℕ}
    (g : JetLeg × V → GeneratorSpace m) (p : Fin 2 → ℝ × ℝ)
    (hV : ∀ x : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d)
    {R : ℝ} (hR : 0 < R)
    (hsum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    {J : Finset CoefficientRgEdge} {n : ℕ} (hn : n ≠ 0) (e : Fin n → J) :
    let Y (r : ℕ) := ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)
      (vacuumPlanarSpatial_markedOuterOrder Q K z L M sites W d e r)
    let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
    let k (S : Finset FieldOccurrence) :=
      vacuumPlanarTaylorMultiplicity e * movingFirstStepMarkedWindowCoefficient Q K L M sites z
        S (coefficientRgSourceTupleMultiIndex e) (W.image firstTreePatchVertexEquiv)
    HasSum (fun r => ExteriorAlgebra.map (vacuumPlanarSpatial_outerSubstitution V p g)
      (Y r - b.coord ∅ (Y r) • b ∅)) (vacuumPlanarSpatial_zeroJetPolynomial V p g k) := by
  classical
  intro Y b k
  let W' := W.image firstTreePatchVertexEquiv
  let occ := vacuumPlanarSpatial_originalOccurrence V
  have hnz : coefficientRgSourceTupleMultiIndex e ≠ 0 := by
    intro hz
    have h := congrArg (fun m : FirstBulkSourceMultiIndex => m.toMultiset.card) hz
    simp [coefficientRgSourceTupleMultiIndex, Multiset.toFinsupp_toMultiset, hn] at h
  have hcoord (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites d) :
      HasSum (fun r => b.coord S (Y r)) (k S) := by
    have h := vacuumPlanarSpatial_outerMarked_hasSum_coord_of_doubleSummable Q K z L M sites
      S W' d hS hR hsum hn e
    refine h.congr_fun (fun r => ?_)
    let read : Algebra d →ₗ[ℂ] ℂ := (b.coord S).comp
      (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)).toLinearMap
    have hs := vacuumPlanarSpatial_markedOuterOrder_summable Q K z L M sites W d e r
    have he := (hs.hasSum.map read.toAddMonoidHom read.continuous_of_finiteDimensional).tsum_eq
    change (∑' a, read _) = read _ at he
    unfold Y vacuumPlanarSpatial_markedOuterOrder
    change read _ = _
    rw [← he]
    apply tsum_congr
    intro a
    dsimp only [W']
    split_ifs
    · simp only [map_smul, smul_eq_mul]
      rfl
    · simp only [map_zero]
  have hOne (x : Fin 2 × V) : k {occ x} = 0 := by
    let S : Finset FieldOccurrence := {occ x}
    let U := firstTreeWindowLabels sites d S
    have hS : S ⊆ firstTreeWindowSupport sites d := Finset.singleton_subset_iff.mpr (hV x)
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S hS
    have hcard : U.card = 1 := by
      rw [← Finset.card_image_of_injective U (firstTreeWindowOutput_injective sites d), him]
      exact Finset.card_singleton _
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard
    have hU : (U.filter (fun j => j.val < d)).card ≠
        (U.filter (fun j => ¬ j.val < d)).card := by
      rw [hj]
      by_cases h : j.val < d
      · simp [Finset.filter_singleton,h, Nat.not_le_of_lt h]
      · simp [Finset.filter_singleton,h, Nat.le_of_not_gt h]
    have hz (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
        movingSourceUnitSignedWindowCoefficient L M K z sites d i S = 0 := by
      unfold movingSourceUnitSignedWindowCoefficient
      have he := initialEndpoint_windowInteraction_coordinate sites d
        (movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d) i) U
      rw [him] at he
      rw [he]
      change (monomialBasis d).coord U _ * _ = _
      rw [vacuumPlanarSpatial_markedUnitTerm_unbalanced K z L M _ i U hU, zero_mul]
    change k S = 0
    unfold k
    rw [vacuumPlanarSpatial_markedWindow_eq_signedCoordinates Q K L M sites z S W' d hS _ hnz]
    simp only [hz, mul_zero, ite_self, tsum_zero]
  exact vacuumPlanarSpatial_outerHasSum_of_coordinates V p g Y k hOne
    (fun S _ => hcoord _ (fun _ h => by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact hV x))

end TiltedIsing.Impl.RG.Packet3

