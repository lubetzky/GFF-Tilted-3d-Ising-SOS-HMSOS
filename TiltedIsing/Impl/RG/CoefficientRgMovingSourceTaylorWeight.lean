-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceMajorant
import TiltedIsing.Impl.RG.FirstTreesSourceScaling
import TiltedIsing.Impl.RG.BulkFirstStepSourceMarkedSupport
import Mathlib.Tactic

/-! # The field weight and common source radius of moving Taylor tuples -/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann Lozenge
open scoped BigOperators

variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Scaling the original moving slow field multiplies every external
generator by the same factor, leaving the fast variables fixed. -/
private theorem firstStepFamilyPatchOriginalExternal_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (site : Fin d → ℤ × ℤ) (x : FirstTreePatchLabel n) :
    firstStepFamilyPatchOriginalExternal S D member c site x =
      (c : ℂ) • firstStepFamilyPatchOriginalExternal S D member 1 site x := by
  unfold firstStepFamilyPatchOriginalExternal
  split_ifs <;> rw [firstTreeTwoColourVector_smul]
  all_goals congr 1 <;> funext j <;> simp only [one_mul, mul_zero, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one] <;> ring

/-- The field-count weight is exactly the effect of scaling the slow
variables in the original moving cumulant (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem movingFirstSourceCombinedCumulant_scale_coordinate
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (y : ι)
    (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U (movingFirstSourceCombinedCumulant L T K y c site p coefficient) =
      (c : ℂ) ^ U.card *
        (monomialBasis d).coord U (movingFirstSourceCombinedCumulant L T K y 1 site p coefficient) := by
  have hscale :
      ExteriorAlgebra.map ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
        (movingFirstSourceCombinedCumulant L T K y 1 site p coefficient) =
      movingFirstSourceCombinedCumulant L T K y c site p coefficient := by
    unfold movingFirstSourceCombinedCumulant
    rw [← firstTreeExternalCumulant_naturality]
    congr 1
    funext v
    rw [map_smul, map_list_prod, List.map_map]
    congr 1
    apply congrArg List.prod
    apply congrArg (fun g => List.map g (firstSourceCombinedWord L T (p v)))
    funext x
    simp only [Function.comp_apply]
    rw [ExteriorAlgebra.map_apply_ι]
    apply congrArg (ExteriorAlgebra.ι ℂ)
    apply Prod.ext
    · rfl
    · exact (firstStepFamilyPatchOriginalExternal_scale
        (fun v => (firstSourceCombinedData L T (p v)).2.2) K y c site (⟨v, x.1⟩, x.2)).symm
  rw [← hscale, Module.Basis.coord_apply, diracScalarMap_coordinate]
  rfl

/-- The uniform source radius weights all multiplicities in the
same actual Taylor tuple. Its absolute sum is bounded by the product
of the moving vertex majorants at that radius. -/
theorem movingSourceTupleTaylor_weighted_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (w : LiquidHoneycombWeights)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    Summable (fun m : FirstBulkSourceMultiIndex =>
      ‖movingSourceTupleTaylor Q w m i‖ * ρ ^ firstBulkSourceDegree m) ∧
    (∑' m : FirstBulkSourceMultiIndex,
      ‖movingSourceTupleTaylor Q w m i‖ * ρ ^ firstBulkSourceDegree m) ≤
        ∏ v, movingSourceVertexMajorant Q w (fun _ => (ρ : ℂ)) (i.2 v) := by
  have h : MvNormBound (∏ v, movingSourceVertexSeries Q w (i.2 v))
      (fun _ => (ρ : ℂ)) (∏ v, movingSourceVertexMajorant Q w (fun _ => (ρ : ℂ)) (i.2 v)) :=
    MvNormBound.prod _ fun v _ => movingSourceVertexSeries_normBound Q w _ (i.2 v)
  have hterm (m : FirstBulkSourceMultiIndex) :
      ‖mvMonomialValue (fun _ => (ρ : ℂ)) m‖ = ρ ^ firstBulkSourceDegree m := by
    unfold mvMonomialValue firstBulkSourceDegree Finsupp.prod Finsupp.sum
    simp only [norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    exact (Finset.prod_pow_eq_pow_sum _ _ _)
  simpa only [MvNormBound, norm_mul, hterm, movingSourceTupleTaylor] using h

end TiltedIsing.Impl.RG
