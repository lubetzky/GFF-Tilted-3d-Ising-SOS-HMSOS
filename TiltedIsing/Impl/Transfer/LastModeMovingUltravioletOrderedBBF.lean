-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedWindow
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputPhase

/-! # The moving planar fibre in the physical output order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- Reading a moving bulk tuple in the order of its physical outputs
replaces the fixed-basis sign by the exterior coordinate sign of the
assigned output word. The planar BBF sum keeps its canonical input factors
and factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedCoefficient_eq_liftedBBF
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Z : Fin (i.1 + 1) → HexCoord) (p' : Fin (i.1 + 1) → FirstTreeCanonicalInput)
    (hp : ∀ v, (p' v).1.1.1 = rgTranslatePlanarEdge (Z v) '' (i.2 v).1.1.1)
    (hb : ∀ v, (p' v).2 = (i.2 v).2)
    (sites : ℕ ≃ HexCoord) {d k : ℕ} (g : Fin k → Fin (2 * d))
    (hg : Function.Injective g) :
    let U := Finset.univ.image g
    let v := firstTreeWindowOutput sites d ∘ g
    let patch j := (firstTreeCanonicalInputData L M (i.2 j)).2.2.translate (Z j)
    let coeff j := firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (i.2 j)
    let words := firstTreePatchWord (fun j => (firstTreeCanonicalInputData L M (i.2 j)).1)
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex (fun j => (firstTreeCanonicalInputData L M (i.2 j)).1)
    (∀ j, coeff j ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.weights).det ≠ 0) →
    initialEndpoint_orderingSign v *
        movingFirstStepSignedGlobalCoefficient Q L M D member 1 sites ⟨i.1, p'⟩ (Finset.univ.image v) =
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (g j) 1)) *
        ((∏ j, firstTreeCanonicalWordPhase L M (i.2 j) *
          (coeff j / (selectedPatchMatrix (firstTreeCanonicalInputData L M (i.2 j)).2.2 D.weights).det)) *
          torusFirstStepBBFCoordinateSum (firstStepFamilyPatchCovariance patch D member)
            (firstTreeInputWordFamily words) (fun j => (label j).2) idx idx
            (firstStepFamilyPatchConvolutionVector patch D member 1 (firstTreeWindowSite sites d) ∘ label) U /
          ((i.1 + 1).factorial : ℂ)) := by
  intro U v patch coeff words label idx hdet
  have himage : Finset.univ.image v = U.image (firstTreeWindowOutput sites d) :=
    Finset.image_image.symm
  rw [himage, lastMode_movingPlanarSignedGlobalCoefficient_eq_liftedBBF Q L M D member i Z p'
    hp hb sites U hdet]
  have hsign := initialEndpoint_orderingSign_window sites g hg
  change initialEndpoint_orderingSign v = _ * initialEndpoint_orderingSign
    (initialEndpoint_windowTuple sites d U) at hsign
  rw [hsign]
  let s := initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U)
  have hs : s * s = 1 := by
    obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign (initialEndpoint_windowTuple sites d U)
      ((firstTreeWindowOutput_injective sites d).comp (U.orderEmbOfFin rfl).injective)
    change s = (σ.sign : ℂ) at hσ
    rw [hσ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  dsimp only [s] at hs
  rw [mul_mul_mul_comm, hs, mul_one]

end TiltedIsing.Impl.Transfer
