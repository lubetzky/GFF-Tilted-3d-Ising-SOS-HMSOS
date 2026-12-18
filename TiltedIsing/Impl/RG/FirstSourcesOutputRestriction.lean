-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialSeries
public import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction
import Mathlib.Tactic

/-! # Exact output-window compatibility for mixed Gaussian sources

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Restriction acts on external generators and retains
the actual Gaussian cumulant, original word signs, and source factorials.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- The actual mixed-source cumulant is natural under every output-site
map, before coefficient extraction. -/
theorem firstSourceCombinedCumulant_restrict
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d e r : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstSourceCombinedCumulant L T D ζ radius c site p coefficient) =
      firstSourceCombinedCumulant L T D ζ radius c (site ∘ f) p coefficient := by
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
    (firstTreePatchFullVector_restrict _ D ζ radius c site f _)

/-- Exact output restriction preserves every logarithmic summand. -/
theorem firstSourceCombinedSeriesTerm_restrict {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d e : ℕ}
    (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e) (i : FirstTreeInputTupleIndex P) :
    ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c site i) =
      firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c (site ∘ f) i := by
  simp only [firstSourceCombinedSeriesTerm,map_smul,firstSourceCombinedCumulant_restrict]

/-- Ordered window enlargement preserves complex coefficients, including
the constant term, with no loss of the fermionic permutation signs. -/
theorem firstSourceCombinedLogCoefficient_restrict {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d e : ℕ}
    (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e) (hf : StrictMono f)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) :
    firstSourceCombinedLogCoefficient L T D ζ radius c (site ∘ f) input coefficient i U =
      firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i
        (U.image (firstTreeOutputIndex f)) := by
  rw [← firstSourceCombinedSeriesTerm_coordinate,← firstSourceCombinedSeriesTerm_coordinate,
    ← firstSourceCombinedSeriesTerm_restrict input coefficient L T D ζ radius c site f i]
  exact firstTreeOrderedRestriction_coordinate
    (OrderEmbedding.ofStrictMono (firstTreeOutputIndex f)
      (firstTreeOutputIndex_strictMono f hf)) U _

end TiltedIsing.Impl.RG
