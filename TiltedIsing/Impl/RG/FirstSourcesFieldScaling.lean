-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesOutputRestriction
public import TiltedIsing.Impl.RG.FirstTreesSourceScaling
import Mathlib.Tactic

/-! # Field-degree scaling for actual mixed-source coefficients

Proposition 5.12 [`prop:conditional-first-step`]; Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The external convolution parameter
scales the actual remaining fields, giving exactly c^|S| on extraction.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

theorem firstSourceCombinedCumulant_scale
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    ExteriorAlgebra.map ((c : ℂ) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (firstSourceCombinedCumulant L T D ζ radius 1 site p coefficient) =
      firstSourceCombinedCumulant L T D ζ radius c site p coefficient := by
  unfold firstSourceCombinedCumulant
  rw [← firstTreeExternalCumulant_naturality]
  congr 1
  funext v
  rw [map_smul,map_list_prod,List.map_map]
  congr 1
  apply congrArg List.prod
  apply congrArg (fun g => List.map g (firstSourceCombinedWord L T (p v)))
  funext x
  simp only [Function.comp_apply]
  rw [ExteriorAlgebra.map_apply_ι]
  exact congrArg (ExteriorAlgebra.ι ℂ)
    (firstTreePatchFullVector_scale _ D ζ radius c site _)

/-- The field-degree weight is a theorem about the actual source
summands, including their logarithmic factorial and ordering signs. -/
theorem firstSourceCombinedSeriesTerm_scale_coordinate {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i) =
    (c : ℂ)^U.card * (monomialBasis d).coord U
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius 1 site i) := by
  have he := congrArg ((monomialBasis d).coord U)
    (firstSourceCombinedCumulant_scale L T D ζ radius c site (input ∘ i.2) (coefficient ∘ i.2))
  simp only [Module.Basis.coord_apply] at he
  rw [diracScalarMap_coordinate] at he
  simp only [firstSourceCombinedSeriesTerm,map_smul,smul_eq_mul]
  simp only [Module.Basis.coord_apply]
  rw [← he]
  ring

end TiltedIsing.Impl.RG
