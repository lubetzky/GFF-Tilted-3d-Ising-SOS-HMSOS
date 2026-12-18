-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesWindowReindex
public import TiltedIsing.Impl.RG.FirstSourcesGlobalConvergence
import Mathlib.Tactic

/-! # Signed first-step coefficients are independent of site enumeration

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Coefficients are transported into one
physical exterior basis before either the window limit or the input sum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- Actual finite first-step coefficient in the physical occurrence basis. -/
@[expose] noncomputable def initialEndpoint_signedWindowCoefficient
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) : ℂ :=
  initialEndpoint_exteriorBasis.repr
    (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n)
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
        (firstTreeWindowSite sites n) i)) S

/-- Arbitrary inclusions preserve signed coefficients of all retained supports. -/
theorem initialEndpoint_signedWindowCoefficient_include
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) {d e : ℕ} (f : Fin d → Fin e)
    (hf : Function.Injective f) (hsite : ∀ i, sites' (f i).val = sites i.val)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d) :
    initialEndpoint_signedWindowCoefficient input coefficient L T D ζ radius c sites d i S =
      initialEndpoint_signedWindowCoefficient input coefficient L T D ζ radius c sites' e i S := by
  have he : firstTreeWindowSite sites' e ∘ f = firstTreeWindowSite sites d := by
    funext j
    exact hsite j
  unfold initialEndpoint_signedWindowCoefficient
  rw [← he, ← firstSourceCombinedSeriesTerm_restrict,
    initialEndpoint_windowInteraction_restrict sites sites' f hf hsite,
    initialEndpoint_supportProjection_coordinate _ S hS]

/-- Any two finite windows containing a given support have the same
actual complex coefficient after transport to the physical basis. -/
theorem initialEndpoint_signedWindowCoefficient_independent
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites sites' : ℕ ≃ (ℤ × ℤ)) (d d' : ℕ)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites d)
    (hS' : S ⊆ firstTreeWindowSupport sites' d') :
    initialEndpoint_signedWindowCoefficient input coefficient L T D ζ radius c sites d i S =
      initialEndpoint_signedWindowCoefficient input coefficient L T D ζ radius c sites' d' i S := by
  let e := max (Finset.univ.sup (fun j : Fin d => sites'.symm (sites j.val) + 1)) d'
  let f : Fin d → Fin e := fun j => ⟨sites'.symm (sites j.val), by
    have h := Finset.le_sup (f := fun j : Fin d => sites'.symm (sites j.val) + 1)
      (Finset.mem_univ j)
    have he := le_max_left (Finset.univ.sup
      (fun j : Fin d => sites'.symm (sites j.val) + 1)) d'
    dsimp only [e]
    omega⟩
  have hf : Function.Injective f := by
    intro j k hjk
    apply Fin.ext
    exact sites.injective (sites'.symm.injective (congrArg Fin.val hjk))
  have he' : d' ≤ e := le_max_right _ _
  exact (initialEndpoint_signedWindowCoefficient_include input coefficient L T D ζ radius c
    sites sites' f hf (fun j => sites'.apply_symm_apply _) i S hS).trans
    (initialEndpoint_signedWindowCoefficient_include input coefficient L T D ζ radius c
      sites' sites' (Fin.castLE he') (Fin.castLE_injective he') (fun _ => rfl) i S hS').symm

/-- Signed infinite-support summand, extracted on the exhaustive window
containing its support. Nonphysical labels remain absent. -/
@[expose] noncomputable def initialEndpoint_signedGlobalCoefficient
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    initialEndpoint_signedWindowCoefficient input coefficient L T D ζ radius c sites
      (firstTreeSupportWindowSize sites S) i S else 0

theorem initialEndpoint_signedGlobalCoefficient_independent
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites sites' : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) :
    initialEndpoint_signedGlobalCoefficient input coefficient L T D ζ radius c sites i S =
      initialEndpoint_signedGlobalCoefficient input coefficient L T D ζ radius c sites' i S := by
  unfold initialEndpoint_signedGlobalCoefficient
  split_ifs with h
  · exact initialEndpoint_signedWindowCoefficient_independent input coefficient L T D ζ radius c
      sites sites' _ _ i S (firstTreePhysicalSupport_subset_window sites S h)
      (firstTreePhysicalSupport_subset_window sites' S h)
  · rfl

/-- The actual signed infinite kernel: the same connected summands and
factorials as the first-step output, transported before summation. -/
@[expose] noncomputable def initialEndpoint_signedEffectiveKernel
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (S : Finset FieldOccurrence) : ℂ :=
  ∑' i : FirstTreeInputTupleIndex P,
    initialEndpoint_signedGlobalCoefficient input coefficient L T D ζ radius 1 sites i S

/-- Enumeration independence includes every fermionic sign, before and
after the infinite sum. No absolute-value comparison is substituted. -/
theorem initialEndpoint_signedEffectiveKernel_independent
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites sites' : ℕ ≃ (ℤ × ℤ)) :
    initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites =
      initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites' := by
  funext S
  apply tsum_congr
  intro i
  exact initialEndpoint_signedGlobalCoefficient_independent input coefficient L T D ζ radius 1
    sites sites' i S

end TiltedIsing.Impl.RG
