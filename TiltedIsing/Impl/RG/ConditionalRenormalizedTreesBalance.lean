-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm
import Mathlib.Tactic

/-! # Colour balance of the actual infinite initial kernel

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Balance is proved from complete-word
colour invariance before passing to infinite input sums and Fermi flavors.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- Actual counts of black and white physical occurrences. -/
@[expose] def InitialEndpointBalancedSupport (S : Finset FieldOccurrence) : Prop :=
  (S.filter (fun x => x.1 = 0)).card = (S.filter (fun x => x.1 = 1)).card

/-- A physical output inclusion preserves each colour count exactly. -/
theorem initialEndpoint_window_colourCount
    (sites : ℕ ≃ (ℤ × ℤ)) (d : ℕ) (U : Finset (Fin (2*d))) (b : Fin 2) :
    ((U.image (firstTreeWindowOutput sites d)).filter (fun x => x.1.val = b.val)).card =
      (U.filter (fun j => if b.val = 0 then j.val < d else ¬ j.val < d)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (firstTreeWindowOutput_injective sites d)]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  congr 1
  fin_cases b <;> by_cases h : j.val < d <;> simp [firstTreeWindowOutput,h]

/-- Every unbalanced physical-support summand of the actual first step is zero. -/
theorem initialEndpoint_globalCoefficient_unbalanced
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence)
    (hS : ¬ InitialEndpointBalancedSupport S) :
    firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S = 0 := by
  unfold firstSourceGlobalCoefficient
  split_ifs with h
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S h)
    have hc₀ := initialEndpoint_window_colourCount sites d U 0
    have hc₁ := initialEndpoint_window_colourCount sites d U 1
    rw [him] at hc₀ hc₁
    have hfilter (b : Fin 4) (v : FieldOccurrence) : v.1 = b ↔ v.1.val = b.val := Fin.ext_iff
    have hu : (U.filter (fun j => j.val < d)).card ≠
        (U.filter (fun j => ¬ j.val < d)).card := by
      intro he
      apply hS
      unfold InitialEndpointBalancedSupport
      simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, ite_false,
        Nat.one_ne_zero, hfilter] using hc₀.trans (he.trans hc₁.symm)
    change (monomialBasis d).coord U
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
        (firstTreeWindowSite sites d) i) = 0
    rw [firstSourceCombinedSeriesTerm, map_smul,
      initialEndpoint_combinedCumulant_unbalanced L T D ζ radius c
        (firstTreeWindowSite sites d) (input ∘ i.2) (coefficient ∘ i.2) U hu, smul_zero]
  · rfl

/-- The actual signed infinite kernel vanishes on every unbalanced support. -/
theorem initialEndpoint_signedEffectiveKernel_unbalanced
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (S : Finset FieldOccurrence) (hS : ¬ InitialEndpointBalancedSupport S) :
    initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites S = 0 := by
  rw [initialEndpoint_signedEffectiveKernel_eq]
  have he : firstSourceEffectiveKernel input coefficient L T D ζ radius sites S = 0 := by
    unfold firstSourceEffectiveKernel firstTreeEffectiveKernel
    simp only [initialEndpoint_globalCoefficient_unbalanced input coefficient L T D ζ radius 1 sites
      _ S hS, tsum_zero]
  rw [he, zero_mul]

/-- The same actual ordered kernel, after forgetting Fermi flavor, is
balanced in the label convention consumed by physical localization. -/
theorem initialEndpoint_orderedSignedKernel_balanced
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (n : ℕ) (α : Fin n → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (x : Fin n → ℤ × ℤ) :
    initialEndpoint_orderedSupport
      (initialEndpoint_signedEffectiveKernel input coefficient L T D ζ radius sites)
      (initialEndpoint_originalTuple α x) = 0 := by
  by_cases hi : Function.Injective (initialEndpoint_originalTuple α x)
  · have hS : ¬ InitialEndpointBalancedSupport
        (Finset.univ.image (initialEndpoint_originalTuple α x)) := by
      intro hs
      apply hα
      unfold InitialEndpointBalancedSupport at hs
      rw [Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi] at hs
      simpa only [initialEndpoint_originalTuple, initialEndpoint_originalColor, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, InfraredBalancedLabels] using hs
    unfold initialEndpoint_orderedSupport
    have hdec : @Finset.image (Fin n) FieldOccurrence
        (fun a b => LinearOrder.toDecidableEq a b) (initialEndpoint_originalTuple α x) Finset.univ =
        Finset.univ.image (initialEndpoint_originalTuple α x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [hdec, initialEndpoint_signedEffectiveKernel_unbalanced input coefficient L T D ζ radius sites _ hS,
      mul_zero]
  · exact initialEndpoint_orderedSupport_repeated _ _ hi

end TiltedIsing.Impl.RG
