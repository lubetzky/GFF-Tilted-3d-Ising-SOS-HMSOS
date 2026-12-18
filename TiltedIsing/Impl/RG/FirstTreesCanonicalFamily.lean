-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchData
public import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
public import TiltedIsing.Impl.RG.CoefficientSplitting
import Mathlib.Tactic

/-! # A common actual thin/fat input family

See the proof of Proposition 5.12 [`prop:conditional-first-step`]. Both parts use the SAME coefficient split certificate.
Thin inputs have the literal identity patch matrix; fat inputs have
the canonically anchored selected matrix. The carrier keeps both parts
of each original planar pattern, even if one coefficient vanishes.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Original pattern and its thin (`false`) or fat (`true`) label. -/
abbrev FirstTreeCanonicalInput := RGPlanarPattern × Bool

/-- The actual selected matrices for both input types, with their
original color enumerations and identity complement. -/
noncomputable def firstTreeCanonicalInputData (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    Σ n t, SelectedPatchSupport n t :=
  if p.2 then firstIntegrationCanonicalData L (firstNodePattern p.1) T else
    ⟨(firstNodePattern p.1).black.card,0,
      selectedPatchIdentitySupport (firstNodePattern p.1).black (firstNodePattern p.1).white
        ((selectedPatchPattern_black_card _).trans (selectedPatchPattern_white_card _).symm)⟩

/-- Thin inputs use no transformation determinant or exceptional form. -/
theorem firstTreeCanonicalInputData_thin_matrix (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (P : RGPlanarPattern) (w : LiquidHoneycombWeights) :
    selectedPatchMatrix (firstTreeCanonicalInputData L T (P,false)).2.2 w = 1 := by
  exact selectedPatchIdentitySupport_matrix _ _ _ _

/-- Both input labels use precisely the same original physical support. -/
theorem firstTreeCanonicalInputData_support (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 =
      (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv := by
  rcases p with ⟨P,c⟩
  cases c
  · apply firstTreePatchSupport_eq_pattern _ P
    · exact selectedPatchIdentitySupport_black_range _ _ _
    · exact selectedPatchIdentitySupport_white_range _ _ _
  · exact firstTreeCanonicalData_support L P T

/-- The number of actual row/column pairs is the original number of
dimers for both labels. This follows from exact physical supports. -/
theorem firstTreeCanonicalInputData_size (L : ℕ+)
    (T : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput) :
    (firstTreeCanonicalInputData L T p).1 = rgPlanarPatternSize p.1 := by
  have h := congrArg Finset.card (firstTreeCanonicalInputData_support L T p)
  rw [firstTreePatchSupport_card,Finset.card_image_of_injective _
    firstTreePatchVertexEquiv.injective,rgPlanarPatternSupportFinset_card] at h
  omega

/-- The actual coefficient of either label, including its edge weights,
read from one common certificate. No replacement size envelope is used. -/
noncomputable def firstTreeCanonicalInputCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (p : FirstTreeCanonicalInput) : ℂ :=
  ((if p.2 then (Q.planarFatPart p.1 : ℝ) else (Q.planarThinPart p.1 : ℝ)) : ℂ) *
    ∏ e ∈ rgPlanarPatternEdges p.1, rgPlanarBerezinEdgeCoefficient w twist e

/-- The two literal input coefficients sum to the original full
coefficient with exactly the same edge weights and phases. -/
theorem firstTreeCanonicalInputCoefficient_add
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (P : RGPlanarPattern) :
    firstTreeCanonicalInputCoefficient Q w twist (P,false) +
      firstTreeCanonicalInputCoefficient Q w twist (P,true) =
      ((F.planarCoefficient β ξ P : ℝ) : ℂ) *
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w twist e := by
  unfold firstTreeCanonicalInputCoefficient
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [← add_mul,← Complex.ofReal_add]
  congr 2
  rw [Q.planar_thin_part_definition,Q.planar_fat_part_definition]
  unfold rgSplitFatCoefficient
  ring

end TiltedIsing.Impl.RG
