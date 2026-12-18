-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGlobalMarked
public import TiltedIsing.Impl.RG.FirstSourcesFieldScaling
import Mathlib.Tactic

/-! # The global mixed-source effective kernel and its anchored norm

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. These are sums of the actual complex cumulants,
with compatible output restrictions and exact field-degree scaling.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

theorem firstSourceGlobalCoefficient_scale
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex P)
    (S : Finset FieldOccurrence) :
    firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S =
      (c : ℂ)^S.card * firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S := by
  by_cases hp : FirstTreePhysicalSupport S
  · simp only [firstSourceGlobalCoefficient,hp,ite_true,firstSourceGlobalWindowCoefficient]
    rw [firstSourceCombinedSeriesTerm_scale_coordinate]
    have hS := firstTreeWindowLabels_image sites (firstTreeSupportWindowSize sites S) S
      (firstTreePhysicalSupport_subset_window sites S hp)
    have hc := congrArg Finset.card hS
    rw [Finset.card_image_of_injective _ (firstTreeWindowOutput_injective _ _)] at hc
    rw [hc]
  · simp [firstSourceGlobalCoefficient,hp]

/-- The actual first-integration effective kernel is the connected
source cumulant series, with the exact logarithmic symmetry factors.
The norm weight is not an argument of this kernel. -/
noncomputable def firstSourceEffectiveKernel
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) : Finset FieldOccurrence → ℂ :=
  firstTreeEffectiveKernel (firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites)

/-- The global kernel has the actual summed source coefficient in every
containing finite window. For nonempty supports the node below proves
that both sides are genuinely absolutely convergent. The extensive
constant is treated separately by the per-volume clause. -/
theorem firstSourceEffectiveKernel_eq_window
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstSourceEffectiveKernel input coefficient L T D ζ radius sites S =
      ∑' i : FirstTreeInputTupleIndex P,
        firstSourceGlobalWindowCoefficient input coefficient L T D ζ radius 1 sites n i S := by
  apply tsum_congr
  intro i
  exact firstSourceGlobalCoefficient_eq_window input coefficient L T D ζ radius 1 sites n i S hS

/-- Finite-window marked bounds imply genuine global source convergence
and the full positive spatial and degree weighted anchored norm. -/
theorem firstSourceEffectiveKernel_bound_of_marked
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex P,
        firstTreeMarkedPolynomialNorm
          (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ δ) :
    (∀ x : FieldOccurrence,
      (∑' i : FirstTreeInputTupleIndex P,
        ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
          (‖firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S‖ * c.val^S.card *
            Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) ∧
    anchoredKernelNorm (firstSourceEffectiveKernel input coefficient L T D ζ radius sites) a c ≤ δ ∧
    ∀ S : Finset FieldOccurrence, S.Nonempty →
      Summable (fun i => ‖firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S‖) ∧
      Summable (fun i => firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S) := by
  have hweight (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) :
      ‖firstSourceGlobalCoefficient input coefficient L T D ζ radius c.val sites i S‖ *
          Real.exp (a.val*anchoredTreeLength S) =
      ‖firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S‖ * c.val^S.card *
          Real.exp (a.val*anchoredTreeLength S) := by
    rw [firstSourceGlobalCoefficient_scale,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos c.property]
    ring
  have habs (x : FieldOccurrence) := firstSourceGlobalCoefficient_absolute_bound
    input coefficient L T D ζ radius c.val sites a.val δ hbound x
  simp only [hweight] at habs
  exact ⟨habs,firstTreeEffectiveKernel_norm_le_of_absolute_bound _ a c δ habs,
    firstTreeEffectiveKernel_summable_of_absolute_bound _ a c δ hδ habs⟩

end TiltedIsing.Impl.RG
