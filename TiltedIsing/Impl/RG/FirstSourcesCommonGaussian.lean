-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedInputs
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # A common Gaussian carrier for repeated original inputs

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Input tuples may repeat vertices and physical sites.
Covariance pullback places every such tuple in one finite Gaussian
algebra. The original paired order and slow convolutions are preserved.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] [LinearOrder V]

/-- Pull a tuple occurrence back to the corresponding original input slot.
The map need not be injective: repeated insertions are retained. -/
noncomputable def firstSourceCommonSlotMap (n : I → ℕ) (p : V → I) :
    Fin (Fintype.card (Σ v : V, Fin (n (p v)))) →
      Fin (Fintype.card (Σ i : I, Fin (n i))) :=
  fun j => (firstTreePatchEnum n).symm
    ⟨p (firstTreePatchEnum (fun v => n (p v)) j).1,
      (firstTreePatchEnum (fun v => n (p v)) j).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary fast covariance on a repeated tuple is exactly the
pullback of the common ordinary fast covariance. -/
theorem firstSourceCommonCovariance_pullback {n t : I → ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff) (p : V → I) :
    (firstTreePatchOriginalCovariance S D).submatrix
      (firstSourceCommonSlotMap n p) (firstSourceCommonSlotMap n p) =
      firstTreePatchOriginalCovariance (fun v => S (p v)) D := by
  ext i j
  simp [Matrix.submatrix,firstTreePatchOriginalCovariance,firstTreePatchRows,
    firstSourceCommonSlotMap,firstTreePatchEnum,Function.comp_def]
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The full original field, including its slow convolution, commutes
with the repeated-occurrence map. -/
theorem firstSourceCommonFullVector_map {n t : I → ℕ} {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (p : V → I) (v : V) (x : Fin (n (p v)) × Bool) :
    gaussianExternalGeneratorMap (firstSourceCommonSlotMap n p) (firstSourceCommonSlotMap n p)
      (firstTreePatchFullVector
        (firstTreePatchOriginalExternal (fun v => S (p v)) D ζ radius c site) (⟨v,x.1⟩,x.2)) =
      firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site)
        (⟨p v,x.1⟩,x.2) := by
  rcases x with ⟨j,b⟩
  cases b <;> simp [firstTreePatchFullVector,gaussianExternalGeneratorMap,
    gaussianGeneratorMap_black,gaussianGeneratorMap_white,firstSourceCommonSlotMap,
    firstTreePatchOriginalExternal,firstTreePatchEnum,Function.comp_def]
  all_goals
    rw [Equiv.symm_apply_apply]

/-- One original complete vertex in the common finite Gaussian algebra.
Its word is supplied in the actual paired source order. -/
noncomputable def firstSourceCommonGaussianVertex {n t : I → ℕ} {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (word : ∀ i, List (Fin (n i) × Bool))
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (site : Fin d → ℤ × ℤ) (coefficient : I → ℂ) (i : I) :
    GaussianExternalAlgebra (Fintype.card (Σ i : I, Fin (n i))) d :=
  coefficient i • ((word i).map (fun x => ExteriorAlgebra.ι ℂ
    (firstTreePatchFullVector (firstTreePatchOriginalExternal S D ζ radius c site)
      (⟨i,x.1⟩,x.2)))).prod

/-- Repeating vertices in the common Gaussian algebra gives exactly the
actual tuple cumulant on its original occurrence carrier. -/
theorem firstSourceCommonGaussianCumulant_pullback {n t : I → ℕ} {d : ℕ}
    (S : ∀ i, SelectedPatchSupport (n i) (t i)) (word : ∀ i, List (Fin (n i) × Bool))
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (site : Fin d → ℤ × ℤ) (coefficient : I → ℂ) (p : V → I) :
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
      (fun v => firstSourceCommonGaussianVertex S word D ζ radius c site coefficient (p v)) =
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance (fun v => S (p v)) D)
      (firstSourceCommonGaussianVertex (fun v => S (p v)) (fun v => word (p v))
        D ζ radius c site (coefficient ∘ p)) := by
  have hv (v : V) : firstSourceCommonGaussianVertex S word D ζ radius c site coefficient (p v) =
      ExteriorAlgebra.map
        (gaussianExternalGeneratorMap (firstSourceCommonSlotMap n p) (firstSourceCommonSlotMap n p))
        (firstSourceCommonGaussianVertex (fun v => S (p v)) (fun v => word (p v))
          D ζ radius c site (coefficient ∘ p) v) := by
    simp only [firstSourceCommonGaussianVertex,map_smul,map_list_prod,List.map_map,
      Function.comp_def,ExteriorAlgebra.map_apply_ι,firstSourceCommonFullVector_map]
  simp_rw [hv]
  rw [gaussianCovarianceJointCumulant_naturality,firstSourceCommonCovariance_pullback]

/-- Repeated-input regrouping for the actual canonical interaction and
pure edge-source vertices. Both kinds are inside the same Berezin
functional, and their original paired order is retained. -/
theorem firstSourceCombinedTupleCumulant_log_coefficient
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (input : I → FirstSourceCombinedInput) (coefficient : I → ℂ) :
    let S := fun i => (firstSourceCombinedData L T (input i)).2.2
    let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input i))
      D ζ radius c site coefficient
    (∑ p : Fin (r+1) → I, (((r+1).factorial : ℂ)⁻¹) •
      firstSourceCombinedCumulant L T D ζ radius c site (input ∘ p) (coefficient ∘ p)) =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional
          (firstTreePatchOriginalCovariance S D)) (∑ i, X i)) (r+1) := by
  dsimp only
  let S := fun i => (firstSourceCombinedData L T (input i)).2.2
  let word := fun i => firstSourceCombinedWord L T (input i)
  let X := firstSourceCommonGaussianVertex S word D ζ radius c site coefficient
  have he (p : Fin (r+1) → I) :
      gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D) (fun v => X (p v)) =
        firstSourceCombinedCumulant L T D ζ radius c site (input ∘ p) (coefficient ∘ p) :=
    firstSourceCommonGaussianCumulant_pullback S word D ζ radius c site coefficient p
  simp_rw [← he]
  exact firstSourceGaussianTupleCumulant_log_coefficient _ X

end TiltedIsing.Impl.RG
