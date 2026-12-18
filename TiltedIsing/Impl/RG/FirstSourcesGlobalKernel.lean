-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesOutputRestriction
public import TiltedIsing.Impl.RG.FirstTreesOutputWindows
import Mathlib.Tactic

/-! # Global physical coefficients of the mixed-source cumulants

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The coefficients are extracted in a containing output
window; compatibility proves they are independent of its size.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Actual source coefficient at a global physical support in a window. -/
noncomputable def firstSourceGlobalWindowCoefficient
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) : ℂ :=
  (monomialBasis n).coord (firstTreeWindowLabels sites n S)
    (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c (firstTreeWindowSite sites n) i)

/-- Compatibility is proved for the actual source coefficients, with no
envelope, nonsingularity or extra source hypothesis. -/
theorem firstSourceGlobalWindowCoefficient_extend
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) {m n : ℕ} (h : m ≤ n)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites m) :
    firstSourceGlobalWindowCoefficient input coefficient L T D ζ radius c sites m i S =
      firstSourceGlobalWindowCoefficient input coefficient L T D ζ radius c sites n i S := by
  have he := firstSourceCombinedLogCoefficient_restrict input coefficient L T D ζ radius c
    (firstTreeWindowSite sites n) (Fin.castLE h) (fun _ _ hij => hij) i
    (firstTreeWindowLabels sites m S)
  rw [firstTreeWindowLabels_extend sites h S hS] at he
  have hsite : firstTreeWindowSite sites n ∘ Fin.castLE h = firstTreeWindowSite sites m := by
    funext j
    rfl
  rw [hsite] at he
  simpa only [firstSourceGlobalWindowCoefficient,← firstSourceCombinedSeriesTerm_coordinate] using he

/-- A single global source summand. Its coefficient is extracted on the
smallest enumeration prefix containing its support. Nonphysical slots
are absent from the source interaction and consequently have coefficient zero. -/
noncomputable def firstSourceGlobalCoefficient
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex P)
    (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    firstSourceGlobalWindowCoefficient input coefficient L T D ζ radius c sites
      (firstTreeSupportWindowSize sites S) i S else 0

/-- Extraction in any containing window gives the same global source
coefficient. In particular, its complex value is independent of window size. -/
theorem firstSourceGlobalCoefficient_eq_window
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S =
      firstSourceGlobalWindowCoefficient input coefficient L T D ζ radius c sites n i S := by
  have hphysical := firstTreeWindowSupport_physical sites n S hS
  rw [firstSourceGlobalCoefficient,if_pos hphysical]
  exact firstSourceGlobalWindowCoefficient_extend input coefficient L T D ζ radius c sites
    (firstTreeSupportWindowSize_le sites n S hS) i S
    (firstTreePhysicalSupport_subset_window sites S hphysical)

end TiltedIsing.Impl.RG
