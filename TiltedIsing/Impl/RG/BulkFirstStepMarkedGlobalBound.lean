-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedGlobalFinite
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedResummation
public import TiltedIsing.Impl.RG.FirstSourcesGlobalConvergence
import Mathlib.Tactic

/-! # Exhausting physical output windows in the full source Taylor norm

Eq. (5.10) [`eq:source-marked-norm`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. Nonnegative summation retains the
source support, including scalar terms and repeated edge marks.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The physical Taylor coefficient of one unrestricted original
cumulant. Input-window restriction is imposed separately. -/
noncomputable def firstBulkGlobalTaylorCoefficient {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) : ℂ :=
  (firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ)*
    firstSourceGlobalCoefficient input coefficient L T D ζ radius c sites i S

/-- Uniform finite-output bounds give a genuine bound on all global
supports and all physical source multi-indices at each fixed root. -/
theorem firstBulkGlobalTaylorCoefficient_absolute_bound {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c a : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (ρ : ℝ≥0) (δ : ℝ≥0∞) (root : FieldOccurrence)
    (hbound : ∀ n,
      (∑' i : FirstTreeInputTupleIndex P, ∑' m : FirstBulkSourceMultiIndex,
        ENNReal.ofReal ((ρ : ℝ)^firstBulkSourceDegree m) *
        firstBulkMarkedPolynomialNorm
          ((firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ) •
            firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) (m.support.biUnion firstBulkSourceEdgeOccurrences) a root) ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex P, ∑' S : Finset FieldOccurrence,
      ∑' m : FirstBulkSourceMultiIndex, if root ∈ firstBulkSourceMarkedSupport S m then
      ENNReal.ofReal (‖firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius c sites i S m‖ *
        (ρ : ℝ)^firstBulkSourceDegree m *
        Real.exp (a*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) ≤ δ := by
  let f := fun (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) =>
    if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius c sites i S m‖ *
        (ρ : ℝ)^firstBulkSourceDegree m *
        Real.exp (a*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
  change (∑' i, ∑' S, ∑' m, f i S m) ≤ δ
  rw [ENNReal.tsum_comm]
  apply ENNReal.summable.tsum_le_of_sum_le
  intro A
  let n := firstTreeSupportWindowSize sites (A.biUnion id)
  have hA (S : Finset FieldOccurrence) (hS : S ∈ A) (hp : FirstTreePhysicalSupport S) :
      S ⊆ firstTreeWindowSupport sites n := by
    have hle : firstTreeSupportWindowSize sites S ≤ n := by
      apply Finset.sup_mono
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨S,hS,hy⟩
    intro y hy
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (firstTreePhysicalSupport_subset_window sites S hp hy)
    exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hle) j,Finset.mem_univ _,
      (firstTreeWindowOutput_extend sites hle j).trans hj⟩
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply le_trans _ (hbound n)
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply ENNReal.tsum_le_tsum
  intro m
  have he (S : Finset FieldOccurrence) : f i S m =
      ENNReal.ofReal ((ρ : ℝ)^firstBulkSourceDegree m) *
        (if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
          (‖firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius c sites i S m‖ *
            Real.exp (a*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) := by
    dsimp only [f]
    split_ifs
    · rw [← ENNReal.ofReal_mul (show 0 ≤ (ρ : ℝ)^firstBulkSourceDegree m from
        pow_nonneg ρ.property _)]
      congr 1
      ring
    · simp
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ bot_le
  exact firstBulkGlobalTaylorCoefficient_finite_marked_le input coefficient L T D ζ radius c sites n i a A root m hA

end TiltedIsing.Impl.RG
