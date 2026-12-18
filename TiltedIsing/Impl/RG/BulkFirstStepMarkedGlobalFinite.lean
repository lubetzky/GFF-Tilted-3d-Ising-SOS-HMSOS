-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGlobalKernel
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedCanonicalRates
public import TiltedIsing.Impl.RG.FirstTreesEffectiveKernels
import Mathlib.Tactic

/-! # Global spatial sum of the actual mixed-source series

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Exhausting physical output supports transfers the
finite-output marked estimates to one global complex effective kernel.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

theorem firstBulkGlobalTaylorCoefficient_finite_marked_le
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex P) (a : ℝ)
    (A : Finset (Finset FieldOccurrence)) (root : FieldOccurrence)
    (m : FirstBulkSourceMultiIndex)
    (hA : ∀ S ∈ A, FirstTreePhysicalSupport S → S ⊆ firstTreeWindowSupport sites n) :
    (∑ S ∈ A, if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖(firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ)*
          firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S‖ *
        Real.exp (a*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) ≤
      firstBulkMarkedPolynomialNorm
        ((firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ) •
          firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c (firstTreeWindowSite sites n) i)
        (firstTreeWindowOutput sites n) (m.support.biUnion firstBulkSourceEdgeOccurrences) a root := by
  let B := A.filter FirstTreePhysicalSupport
  let localTerm := fun U : Finset (Fin (2*n)) => (if root ∈ firstBulkSourceMarkedSupport (U.image (firstTreeWindowOutput sites n)) m then
      ENNReal.ofReal (‖(monomialBasis n).coord U
        ((firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ) •
          firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c (firstTreeWindowSite sites n) i)‖ *
        Real.exp (a*anchoredTreeLength (firstBulkSourceMarkedSupport (U.image (firstTreeWindowOutput sites n)) m))) else 0)
  have hB (S : Finset FieldOccurrence) (hS : S ∈ B) : S ⊆ firstTreeWindowSupport sites n :=
    hA S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn (firstTreeWindowLabels sites n) (↑B : Set (Finset FieldOccurrence)) := by
    intro S hS V hV he
    have hs := firstTreeWindowLabels_image sites n S (hB S hS)
    have hv := firstTreeWindowLabels_image sites n V (hB V hV)
    rw [he] at hs
    exact hs.symm.trans hv
  calc
    _ = ∑ S ∈ B, if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
        (‖(firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ)*
          firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S‖ *
          Real.exp (a*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hp : FirstTreePhysicalSupport S
      · simp only [hp,ite_true]
      · simp [firstSourceGlobalCoefficient,hp]
    _ = ∑ S ∈ B, localTerm (firstTreeWindowLabels sites n S) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [firstSourceGlobalCoefficient_eq_window input coefficient L T D ζ radius c sites n i S (hB S hS)]
      unfold firstSourceGlobalWindowCoefficient localTerm
      rw [firstTreeWindowLabels_image sites n S (hB S hS)]
      simp only [map_smul,smul_eq_mul]
    _ = ∑ U ∈ B.image (firstTreeWindowLabels sites n), localTerm U :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ U : Finset (Fin (2*n)), localTerm U := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros; exact bot_le
    _ = _ := by
      unfold firstBulkMarkedPolynomialNorm
      apply Finset.sum_congr rfl
      intro U hU
      simp only [localTerm,firstBulkSourceMarkedSupport,Finset.union_comm]

end TiltedIsing.Impl.RG
