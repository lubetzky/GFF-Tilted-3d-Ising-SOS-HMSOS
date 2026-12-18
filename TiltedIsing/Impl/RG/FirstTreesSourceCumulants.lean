-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceSlots
public import TiltedIsing.Impl.RG.FirstTreesSourceOrdering
public import TiltedIsing.Impl.RG.FirstTreesSourceConvolution
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSeries
import Mathlib.Tactic

/-! # Actual paired-source cumulants and the canonical transformed comparison

Lemma 4.2 [`lem:pattern-algebra`]; Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The source input
retains its paired-edge ordering. It is evaluated with the ordinary fast
covariance and ordinary slow convolutions, before any patch transform.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Actual connected coefficient with the source's paired-edge words.
The coefficient already includes all original dimer edge weights.
-/
noncomputable def firstTreeCanonicalSourceCumulant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstTreeCanonicalInput) : Algebra d :=
  let S := fun v => (firstTreeCanonicalInputData L T (p v)).2.2
  let e := firstTreePatchOriginalExternal S D ζ radius c site
  gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
    (fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v) •
      ((firstTreeCanonicalSourceWord L T (p v)).map
        (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod)

/-- Paired ordering changes the complex cumulant by the product of its
vertex phases; it preserves every coefficient norm. The selected-matrix
transformation, including slow convolutions, is justified by the proved
source equality, rather than by defining the source to be transformed.
-/
theorem firstTreeCanonicalSourceCumulant_coordinate_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstTreeCanonicalInput)
    (hdet : ∀ v, firstTreeCanonicalInputCoefficient Q D.weights twist (p v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T (p v)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (firstTreeCanonicalSourceCumulant Q L T D twist ζ radius c site p)‖ =
      ‖(monomialBasis d).coord U (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p)‖ := by
  let S := fun v => (firstTreeCanonicalInputData L T (p v)).2.2
  let e := firstTreePatchOriginalExternal S D ζ radius c site
  have hphase (v : Fin (r+1)) :
      ∃ z : ℂ, ‖z‖ = 1 ∧
        firstTreeCanonicalInputCoefficient Q D.weights twist (p v) •
          ((firstTreeCanonicalSourceWord L T (p v)).map
            (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod =
        z • (firstTreeCanonicalInputCoefficient Q D.weights twist (p v) •
          firstTreePatchFullInput e v) := by
    obtain ⟨z,hz,he⟩ := firstTreeExteriorWord_perm_phase
      (firstTreeCanonicalSourceWord_perm L T (p v))
      (fun x => firstTreePatchFullVector e (⟨v,x.1⟩,x.2))
    refine ⟨z,hz,?_⟩
    simp only [List.map_append,List.prod_append,List.map_ofFn,Function.comp_def,
      List.prod_ofFn,← ExteriorAlgebra.ιMulti_apply] at he
    rw [he,smul_comm]
    rfl
  have hn := firstTreeCumulant_coordinate_norm_of_phases
    (firstTreePatchOriginalCovariance S D) _ _ hphase U
  change ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (firstTreePatchOriginalCovariance S D) _)‖ = _
  apply hn.trans
  rw [firstTreePatchOriginalCumulant_eq S D ζ radius c site _ hdet]
  rfl

/-- Actual paired-source logarithmic summand, with its exact (r+1)!
symmetry factor. Both labels are parts of the same source coefficient.
-/
noncomputable def firstTreeCanonicalSourceSeriesTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ •
    firstTreeCanonicalSourceCumulant Q L T D twist ζ radius c site i.2

theorem firstTreeCanonicalSourceSeriesTerm_coordinate_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i)‖ =
      ‖(monomialBasis d).coord U (firstTreeCanonicalSeriesTerm Q L T D twist ζ radius c site i)‖ := by
  simp only [firstTreeCanonicalSourceSeriesTerm,firstTreeCanonicalSeriesTerm,map_smul,norm_smul]
  rw [firstTreeCanonicalSourceCumulant_coordinate_norm Q L T D twist ζ radius c site i.2
    (fun v => hdet (i.2 v)) U]

end TiltedIsing.Impl.RG
