-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesLinearExternal
public import TiltedIsing.Impl.RG.FirstTreesPatchCovariance
import Mathlib.Tactic

/-! # Gaussian linkage for the actual family of selected patch matrices

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A separate matrix acts within
each input, even when physical supports overlap. Its block column map
pulls back the ordinary fast covariance to the actual transformed
cross-input covariance used in the finite tree estimate.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Ordinary fast covariance on all original input/dimer occurrence labels. -/
noncomputable def firstTreePatchOriginalCovariance {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff) :
    Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ :=
  fun i j => firstIntegrationFastKernel D
    (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
      (firstTreePatchEnum n j).2)-firstTreePatchRows S i)

/-- The actual selected matrix acts separately on each input's columns.
An equality of input labels transports only the finite index type. -/
noncomputable def firstTreePatchColumnMatrix {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff) :
    Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ :=
  fun j k => if h : (firstTreePatchEnum n k).1 = (firstTreePatchEnum n j).1 then
    selectedPatchMatrix (S (firstTreePatchEnum n j).1) D.weights
      (h ▸ (firstTreePatchEnum n k).2) (firstTreePatchEnum n j).2 else 0

/-- The full block column map gives exactly the selected-matrix
cross-input covariance. All physical coincidences are retained. -/
theorem firstTreePatchCovariance_pullback {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff) :
    firstTreePatchCovariance S D = fun i j =>
      ∑ k, firstTreePatchColumnMatrix S D j k * firstTreePatchOriginalCovariance S D i k := by
  ext i j
  rw [firstTreePatchCovariance_apply]
  symm
  calc
    _ = ∑ z : Σ v : V, Fin (n v),
        (if h : z.1 = (firstTreePatchEnum n j).1 then
          selectedPatchMatrix (S (firstTreePatchEnum n j).1) D.weights
            (h ▸ z.2) (firstTreePatchEnum n j).2 else 0) *
        firstIntegrationFastKernel D
          (selectedPatchFourierCoord (-(S z.1).black z.2)-firstTreePatchRows S i) := by
      apply Fintype.sum_equiv (firstTreePatchEnum n)
      intro k
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (firstTreePatchEnum n j).1]
      · simp
      · intro v hv hne
        simp [hne]
      · simp

/-- The actual coefficient-valued Gaussian cumulant before and after
all per-input fat transformations is the same after covariance pullback.
No positivity or determinant bound is assumed for this algebraic identity. -/
theorem firstTreePatchGaussianBridge {n t : V → ℕ} {d : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I]
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (X : I → GaussianExternalAlgebra (Fintype.card (Σ i : V, Fin (n i))) d) :
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
      (fun i => ExteriorAlgebra.map
        (firstTreeColumnExternalMap id (firstTreePatchColumnMatrix S D)) (X i)) =
      gaussianCovarianceJointCumulant (firstTreePatchCovariance S D) X := by
  have h := firstTreeColumnCumulant_naturality
    (firstTreePatchOriginalCovariance S D) id (firstTreePatchColumnMatrix S D) X
  exact h.trans (congrArg (fun C => gaussianCovarianceJointCumulant C X)
    (firstTreePatchCovariance_pullback S D).symm)

end TiltedIsing.Impl.RG
