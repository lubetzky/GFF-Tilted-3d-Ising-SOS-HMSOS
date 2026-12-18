-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneQuadraticDilation
public import TiltedIsing.Impl.Reference.PositionShellTrim
import Mathlib.Tactic

/-! # Dyadic transport through the common plane Taylor trim -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

/-- Each plane Taylor branch commutes with transport by one half. Each
derivative added by the branch contributes one factor of one half. -/
theorem NativePositionTrim.measure_half {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) U.variation)
    (hQuad : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a b : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) b) U.variation)
    (branch : trim.Branch) :
    let half := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => (1/2 : ℝ) • x
    trim.measure nativePositionTrimGeometryP (U.map half) branch =
      (1/2 : ℝ)^(ordinaryJetOrder (trim.directions branch) - ordinaryJetOrder dirs) •
        (trim.measure nativePositionTrimGeometryP U branch).map half := by
  intro half
  cases trim with
  | keep h =>
    simp [NativePositionTrim.measure, NativePositionTrim.directions]
  | quadratic hf hm h =>
    subst f m
    let b : Fin 2 × Fin 2 := branch
    have hOrder : ordinaryJetOrder (nativeSquareQuadraticDirs b) - ordinaryJetOrder dirs = 2 := by
      rw [h]
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativeSquareQuadraticDirs]
    let mom (v : ℝ × ℝ) := nativePositionQuadraticComponent v b.1 *
      nativePositionQuadraticComponent v b.2
    change nativePositionQuadraticTaylorRowP 1 mom (U.map half) =
      (1/2 : ℝ)^(ordinaryJetOrder (nativeSquareQuadraticDirs b) - ordinaryJetOrder dirs) •
        (nativePositionQuadraticTaylorRowP 1 mom U).map half
    rw [hOrder]
    have hInt := hQuad (.inl 0) 1 b.1 b.2
    simpa only [mom, half, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      nativePositionQuadraticTaylorRowP_half (![b.1,b.2]) 1 U
        (by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hInt)
  | slope hf hm h =>
    subst f m
    let b : Fin 2 := branch
    have hOrder :
        ordinaryJetOrder (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b) -
          ordinaryJetOrder dirs = 1 := by
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativeSquareQuadraticSlopeDirs]
      omega
    let mom (v : ℝ × ℝ) := nativePositionQuadraticComponent v b
    change nativePositionQuadraticTaylorRowP 0 mom (U.map half) =
      (1/2 : ℝ)^(ordinaryJetOrder (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b) -
        ordinaryJetOrder dirs) • (nativePositionQuadraticTaylorRowP 0 mom U).map half
    rw [hOrder]
    simpa only [mom, half, Fin.prod_univ_one] using nativePositionQuadraticTaylorRowP_half
      (fun _ : Fin 1 => b) 0 U (by simpa only [Fin.prod_univ_one] using hLin (.inl 0) 1 b)
  | quartic hf _ h =>
    let pin : Fin f ⊕ Fin m := .inl (Fin.cast hf.symm 0)
    let b : Fin f × Fin 2 := branch
    have hOrder : ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs = 1 := by
      classical
      rw [h]
      simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]
    change nativePositionFirstTaylorRow (referenceUV_reanchor pin) (U.map half) b =
      (1/2 : ℝ)^(ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs) •
        (nativePositionFirstTaylorRow (referenceUV_reanchor pin) U b).map half
    rw [hOrder, pow_one]
    exact nativePositionFirstTaylorRow_plane_half pin b U (hLin pin b.1 b.2)
  | marked _ hm h =>
    let pin : Fin f ⊕ Fin m := .inr (Fin.cast hm.symm 0)
    let b : Fin f × Fin 2 := branch
    have hOrder : ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs = 1 := by
      classical
      rw [h]
      simp [ordinaryJetOrder, nativeSquareFirstTrimDirs, apply_ite]
    change nativePositionFirstTaylorRow (referenceUV_reanchor pin) (U.map half) b =
      (1/2 : ℝ)^(ordinaryJetOrder (nativeSquareFirstTrimDirs b) - ordinaryJetOrder dirs) •
        (nativePositionFirstTaylorRow (referenceUV_reanchor pin) U b).map half
    rw [hOrder, pow_one]
    exact nativePositionFirstTaylorRow_plane_half pin b U (hLin pin b.1 b.2)

end TiltedIsing.Impl.Reference.Packet7R1
