-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalCumulantMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportPlanar

/-! # The regular signed planar coefficient at one labelled tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical ENNReal

/-- The signed planar coefficient used in the regular ultraviolet
comparison. Each history sum keeps the exterior signs of its two
windows and the character of the lifted external vertices
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def LastModeMovingPlanarLabelCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (cert : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (a₁ : ι) (r : ℝ) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (sites : ℕ ≃ HexCoord) (value : Finset (Fin (2 * d)) → ℂ) : Prop :=
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let Γ := rgPeriodLattice T.basis
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let choice := {Q : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
      firstTreeRoleCount (firstTreeChoiceRole colour Q) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour Q) .fastBlack}
    let role (Q : choice) := firstTreeChoiceRole colour Q.val
    let q (Q : choice) := firstTreeRoleCount (role Q) .fastBlack
    let e (Q : choice) := firstTreeRoleCount (role Q) .external
    let occ (Q : choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role Q) Q.property)
    let rows (Q : choice) (i : Fin (q Q)) := (label (firstTreeRoleBlackSlot (role Q) Q.property i)).1
    let cols (Q : choice) (i : Fin (q Q)) := (label (firstTreeRoleWhiteSlot (role Q) Q.property i)).1
    let slot (Q : choice) := label ∘ firstTreeRoleExternalSlot (role Q) Q.property
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let histories (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
    let index (Q : choice) (pin : Fin (e Q)) :=
      (Fin (m + 1) → Γ) × {δ : Fin (e Q) → Γ // δ pin = 0}
    let enum (Q : choice) (U : Finset (Fin (2 * d))) (hU : U.card = e Q) : Fin (e Q) ≃ U :=
      (finCongr ((Fintype.card_coe U).trans hU).symm).trans (Fintype.equivFin U).symm
    let vertex (Q : choice) (U : Finset (Fin (2 * d))) (hU : U.card = e Q) (j : Fin (e Q)) :
        HexVertex :=
      let i := (enum Q U hU j).val
      (x i, (out i).2)
    let window (Q : choice) (pin : Fin (e Q)) (U : Finset (Fin (2 * d))) (hU : U.card = e Q)
        (z : index Q pin) :=
      firstTreeSupportWindowSize sites (Finset.univ.image (fun j =>
        torusFirstStepImageOutputOccurrence
          ((vertex Q U hU j).1 + (z.2.val j).val, (vertex Q U hU j).2)))
    let planarPhase := ∏ i, firstTreeCanonicalWordPhase L M (p i) *
      (firstTreeCanonicalInputCoefficient cert cut.cutoff.weights (fun _ => 1) (p i) /
        (selectedPatchMatrix (patch i) cut.cutoff.weights).det)
    let outputPhase (Q : choice) (U : Finset (Fin (2 * d))) (hU : U.card = e Q) :=
      ∏ j, torusFirstStepImageVertexPhase y (vertex Q U hU j)
    ∃ reference : (Q : choice) → (S : Finset (ForestPair (Fin (m + 1)))) →
        ContractionHistory (q Q) S.toList.length → Finset (Fin (2 * d)) → ℂ,
    (∀ (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))), S ∈ wickSpanningTrees →
      ∀ (h : ContractionHistory (q Q) S.toList.length), h ∈ histories Q S →
      ∀ (U : Finset (Fin (2 * d))) (he : 0 < e Q) (hU : U.card = e Q),
      let pin : Fin (e Q) := ⟨0, he⟩
      ∃ g : ∀ z : index Q pin, Fin (e Q) → Fin (2 * window Q pin U hU z),
      (∀ z, Function.Injective (g z)) ∧
      (∀ z j, firstTreeWindowOutput sites (window Q pin U hU z) (g z j) =
        torusFirstStepImageOutputOccurrence
          ((vertex Q U hU j).1 + (z.2.val j).val, (vertex Q U hU j).2)) ∧
      HasSum (fun z =>
        let Sz i := (patch i).translate (z.1 i).val
        let CP := (firstStepFamilyPatchCovariance Sz D a₁).submatrix
          ((firstTreePatchEnum n).symm ∘ rows Q) ((firstTreePatchEnum n).symm ∘ cols Q)
        let ext i := firstStepFamilyPatchConvolutionVector Sz D a₁ r
          (firstTreeWindowSite sites (window Q pin U hU z)) (slot Q i)
        let UW := Finset.univ.image (g z)
        let coordT := (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ (e Q)
          (fun j => Pi.single (enum Q U hU j).val 1))
        let coordW := (monomialBasis (window Q pin U hU z)).coord UW
          (ExteriorAlgebra.ιMulti ℂ (e Q) (fun j => Pi.single (g z j) 1))
        let twist := ∏ j, torusFirstStepImageBoundaryCharacter T y (vertex Q U hU j).2 (z.2.val j)
        ((outputPhase Q U hU)⁻¹ * ((twist * planarPhase) * (coordT * coordW))) *
          ∑ v, torusFirstStepBBFCoordinateSummand (occ Q) CP ext UW S h v) (reference Q S h U)) ∧
    (∀ (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))),
      (e Q = 0 ∨ U.card ≠ e Q) → reference Q S h U = 0) ∧
    ∀ U, value U = ∑ Q : choice, ∑ S ∈ wickSpanningTrees,
      ∑ h ∈ histories Q S, reference Q S h U

end TiltedIsing.Impl.Transfer
