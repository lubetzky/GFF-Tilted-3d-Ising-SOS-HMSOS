-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedScale
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExternalScale
import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Signed planar output coefficients as finite sums over histories -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- At a fixed planar lift, the factorial times the ordered signed bulk
coefficient is the moving BBF history sum. The representative radius is
included in every exterior leg, and only choices of the output degree
contribute (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedCoefficient_eq_histories
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Z : Fin (i.1 + 1) → HexCoord)
    (r : ℝ) (sites : ℕ ≃ HexCoord) {d k : ℕ} (g : Fin k → Fin (2 * d))
    (hg : Function.Injective g) :
    let U := Finset.univ.image g
    let v := firstTreeWindowOutput sites d ∘ g
    let p j := firstBulkInputTranslation (Z j) (i.2 j)
    let n j := (firstTreeCanonicalInputData L M (i.2 j)).1
    let patch j := (firstTreeCanonicalInputData L M (i.2 j)).2.2
    let raised j := (patch j).translate (Z j)
    let coeff j := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 j)
    let phase := ∏ j, firstTreeCanonicalWordPhase L M (i.2 j) *
      (coeff j / (selectedPatchMatrix (patch j) D.weights).det)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let idx := firstTreePatchSlotIndex n
    let choices := {P : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}
    let role (P : choices) := firstTreeChoiceRole colour P.val
    let e (P : choices) := firstTreeRoleCount (role P) .external
    let occ (P : choices) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role P) P.property)
    let rows (P : choices) := idx ∘ firstTreeRoleBlackSlot (role P) P.property
    let cols (P : choices) := idx ∘ firstTreeRoleWhiteSlot (role P) P.property
    let ext (P : choices) := label ∘ firstTreeRoleExternalSlot (role P) P.property
    (∀ j, coeff j ≠ 0 → (selectedPatchMatrix (patch j) D.weights).det ≠ 0) →
    ((i.1 + 1).factorial : ℂ) *
        (initialEndpoint_orderingSign v *
          movingFirstStepSignedGlobalCoefficient Q L M D member r sites ⟨i.1, p⟩ (Finset.univ.image v)) =
      phase * (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (g j) 1)) *
        ∑ P : choices, if e P = k then
          ∑ S ∈ wickSpanningTrees,
            ∑ h ∈ compatibleContractionHistories S.toList (occ P).blackVertex (occ P).whiteVertex,
              ∑ f, torusFirstStepBBFCoordinateSummand (occ P)
                ((firstStepFamilyPatchCovariance raised D member).submatrix (rows P) (cols P))
                (fun j => firstStepFamilyPatchConvolutionVector raised D member r
                  (firstTreeWindowSite sites d) (ext P j)) U S h f
        else 0 := by
  intro U v p n patch raised coeff phase words label colour idx choices role e occ rows cols ext hdet
  have hp (j : Fin (i.1 + 1)) :
      (p j).1.1.1 = rgTranslatePlanarEdge (Z j) '' (i.2 j).1.1.1 :=
    firstBulkTranslatePattern_set _ _
  have hscale := lastMode_movingPlanarOrderedCoefficient_eq_scaledLiftedBBF
    Q L M D member i Z p hp (fun _ => rfl) r sites g hg hdet
  let coord := (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (g j) 1))
  let bbf := torusFirstStepBBFCoordinateSum (firstStepFamilyPatchCovariance raised D member)
    (firstTreeInputWordFamily words) colour idx idx
    (firstStepFamilyPatchConvolutionVector raised D member 1 (firstTreeWindowSite sites d) ∘ label) U
  let fact : ℂ := (i.1 + 1).factorial
  change _ = (r : ℂ) ^ k * (coord * (phase * bbf / fact)) at hscale
  rw [hscale]
  have hfact : fact ≠ 0 := by
    dsimp only [fact]
    exact_mod_cast Nat.factorial_ne_zero (i.1 + 1)
  have hmul :
      fact * ((r : ℂ) ^ k * (coord * (phase * bbf / fact))) =
        phase * coord * ((r : ℂ) ^ k * bbf) := by
    field_simp
  rw [hmul]
  congr 1
  have hcard : U.card = k := by
    unfold U
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  unfold bbf torusFirstStepBBFCoordinateSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  by_cases he : e P = k
  · rw [if_pos he]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro f _
    have hr : (r : ℂ) ^ k = (r : ℂ) ^ e P := congrArg ((r : ℂ) ^ ·) he.symm
    rw [lastMode_planarBBFCoordinateSummand_scale, hr]
    rfl
  · rw [if_neg he]
    simp only [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro h _
    apply Finset.sum_eq_zero
    intro f _
    have hzero := Reference.coord_ιMulti_eq_zero_of_card_ne
      (fun j : Fin (e P) => (Pi.single (f j) 1 : GeneratorSpace d)) (hcard ▸ Ne.symm he)
    rw [torusFirstStepBBFCoordinateSummand_eq_zero_of_coord _ _ _ _ _ _ _ hzero, mul_zero]

end TiltedIsing.Impl.Transfer
