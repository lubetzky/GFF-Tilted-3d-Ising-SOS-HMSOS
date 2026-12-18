-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedPrincipal
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedExternal
import Mathlib.Tactic

/-! # Degenerate histories in the moving ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- A history that contracts every fast slot has no residual
determinant discrepancy. The two residual interpolation integrals are
both one, for the torus covariance and every principal planar lift
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingResidualIntegral_eq_one_of_empty
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ) (h : ContractionHistory q S.toList.length)
    (hEmpty : q - S.toList.length = 0) :
    (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C s h).det) = 1 := by
  have : IsEmpty (Fin (q - S.toList.length)) := by rw [hEmpty]; infer_instance
  simp [Matrix.det_isEmpty, Measure.real, Real.volume_Icc_pi]

/-- In a colour-mismatched external assignment the lifted torus product
and the planar BBF summand both vanish. This is the complementary case
to the signed principal image identity, on the same planar output
labels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_colourMismatch_vanishes
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (Z : V → rgPeriodLattice T.basis)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (patch : ∀ v, SelectedPatchSupport (n v) (t v))
    {q k d : ℕ} (a : GaussianOccurrenceFamily V (q + q + k))
    (cov : Matrix (Fin q) (Fin q) ℂ)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (U : Finset (Fin (2 * d))) (label : Fin k → Fin (2 * d))
    (slot : Fin k → FirstTreePatchLabel n)
    (x : Fin k → HexCoord) (o : Fin k → Bool) (δ : Fin k → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord)
    (hwindow : ∀ j, firstTreeWindowOutput sites d (label j) =
      torusFirstStepImageOutputOccurrence (x j + (δ j).val, o j))
    (j : Fin k) (hmismatch : (slot j).2 = o j) :
    (∏ i, lastModeUltravioletLiftedExternalEntry K cut y cB cW b w
      (slot i) (o i) (x i) (Z (slot i).1.1) (δ i)) = 0 ∧
    torusFirstStepBBFCoordinateSummand a cov
      (fun i => firstStepFamilyPatchConvolutionVector patch bulk member 1
        (firstTreeWindowSite sites d) (slot i)) U S h label = 0 := by
  have hlift :
      lastModeUltravioletLiftedExternalEntry K cut y cB cW b w
        (slot j) (o j) (x j) (Z (slot j).1.1) (δ j) = 0 := by
    rw [← hmismatch]
    cases hj : (slot j).2 <;> simp [lastModeUltravioletLiftedExternalEntry, hj]
  refine ⟨Finset.prod_eq_zero (Finset.mem_univ j) hlift, ?_⟩
  have hcol := congrArg Prod.fst (hwindow j)
  have hplanar : firstStepFamilyPatchConvolutionVector patch bulk member 1
      (firstTreeWindowSite sites d) (slot j) (label j) = 0 := by
    cases ho : o j with
    | false =>
        have hj : (label j).val < d := by
          by_contra! hge
          simp [firstTreeWindowOutput, torusFirstStepImageOutputOccurrence,
            firstTreePlanarOccurrence, ho, not_lt.mpr hge] at hcol
        rw [firstStepFamilyPatchConvolutionVector, ite_eq_right (by simp [hmismatch, ho]),
          firstTreeTwoColourVector_apply_lt _ _ _ hj]
    | true =>
        have hj : d ≤ (label j).val := by
          by_contra! hlt
          simp [firstTreeWindowOutput, torusFirstStepImageOutputOccurrence,
            firstTreePlanarOccurrence, ho, hlt] at hcol
        rw [firstStepFamilyPatchConvolutionVector, ite_eq_left (by simp [hmismatch, ho]),
          firstTreeTwoColourVector_apply_ge _ _ _ hj]
  have hprod : (∏ i, firstStepFamilyPatchConvolutionVector patch bulk member 1
      (firstTreeWindowSite sites d) (slot i) (label i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hplanar
  unfold torusFirstStepBBFCoordinateSummand
  rw [hprod]
  simp

end TiltedIsing.Impl.Transfer
