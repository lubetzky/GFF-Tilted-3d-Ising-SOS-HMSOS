-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceExterior
public import TiltedIsing.Impl.RG.FirstTreesPatchExternalVectors
import Mathlib.Tactic

/-! # Exact external convolution linkage for the per-input transformation

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The actual transformed external fields
are the same column combinations as the fast fields, with the original
slow convolution evaluated at the original black vertices.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

theorem firstTreeTwoColourVector_sum_smul {I : Type*} [Fintype I] {d : ℕ}
    (a : I → ℂ) (f g : I → Fin d → ℂ) :
    (∑ i, a i • firstTreeTwoColourVector (f i) (g i)) =
      firstTreeTwoColourVector (fun j => ∑ i, a i*f i j) (fun j => ∑ i, a i*g i j) := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,firstTreeTwoColourVector]
  generalize Fin.cast (two_mul d) j = k
  have hr (i : Fin d) : i.addNat d = Fin.natAdd d i := Fin.ext (Nat.add_comm _ _)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp only [hr,Fin.append_left,Fin.append_right]

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The literal slow convolution of the original, untransformed physical
fields, on the complete occurrence carrier of the input tuple. -/
noncomputable def firstTreePatchOriginalExternal {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) : GeneratorSpace d :=
  if x.2 then firstTreeTwoColourVector
    (fun j => ((c*Real.sqrt radius : ℝ) : ℂ) *
      firstIntegrationExternalKernel D.weights ζ (2*radius) 0
        (selectedPatchFourierCoord (-(S x.1.1).white x.1.2)-site j))
    (fun _ : Fin d => 0)
  else firstTreeTwoColourVector (fun _ : Fin d => 0)
    (fun j => ((c/Real.sqrt radius : ℝ) : ℂ) *
      firstIntegrationExternalKernel D.weights ζ (2*radius) 0
        (selectedPatchFourierCoord (-(S x.1.1).black x.1.2)-site j))

/-- The transformed slow convolutions in the majorized actual cumulant
are exactly the column transform of the source slow fields. -/
theorem firstTreePatchTransformExternal_original {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ) :
    firstTreePatchTransformExternal S D
      (firstTreePatchOriginalExternal S D ζ radius c site) =
      firstTreePatchConvolutionVector S D ζ radius c site := by
  funext x
  obtain ⟨⟨v,i⟩,b⟩ := x
  cases b
  · simp only [firstTreePatchTransformExternal,firstTreePatchOriginalExternal,
      firstTreePatchConvolutionVector,Bool.false_eq_true,ite_false]
    rw [firstTreeTwoColourVector_sum_smul]
    congr 1
    · funext j
      simp
    · funext j
      have hcentre : (firstTreePatchBlackPosition (S v) i).1 = firstBalanceBlackCentre (S v) i := by
        unfold firstTreePatchBlackPosition firstBalanceBlackCentre
        split_ifs <;> rfl
      rw [hcentre,firstBalanceBlackKernel,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hsub : firstBalanceBlackCentre (S v) i - (firstBalanceBlackCentre (S v) i-site j) =
          site j := by abel
      rw [hsub]
      ring
  · rfl

/-- Source-connected coefficients are equal to the actual transformed
coefficients already estimated by the tree bounds. This statement is
about the original fast covariance and original slow fields. -/
theorem firstTreePatchOriginalCumulant_eq {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (site : Fin d → ℤ × ℤ)
    (coefficient : V → ℂ)
    (hdet : ∀ v, coefficient v ≠ 0 → (selectedPatchMatrix (S v) D.weights).det ≠ 0) :
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
      (fun v => coefficient v • firstTreePatchFullInput
        (firstTreePatchOriginalExternal S D ζ radius c site) v) =
      firstTreePatchCumulant S D coefficient (firstTreePatchConvolutionVector S D ζ radius c site) := by
  rw [← firstTreePatchTransformExternal_original S D ζ radius c site]
  exact firstTreePatchSourceCumulant_eq S D coefficient _ hdet

end TiltedIsing.Impl.RG
