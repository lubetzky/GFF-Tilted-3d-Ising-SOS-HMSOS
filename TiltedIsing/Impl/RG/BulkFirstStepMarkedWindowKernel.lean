-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedGlobalBound
public import TiltedIsing.Impl.RG.BulkFirstStepWindowKernels
import Mathlib.Tactic

/-! # One physical source Taylor kernel on every finite input window

Theorem 5.13 [`thm:bulk-first-step`]. The coefficient is the original cumulant coefficient
with its physical edge multi-index and the original input restriction.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Restrict the actual source Taylor summand to the original physical
input window, independently of the output extraction window. -/
noncomputable def firstBulkWindowTaylorSummand {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex)
    (i : FirstTreeInputTupleIndex P) (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) : ℂ :=
  if ∀ v, (match input (i.2 v) with
    | .inl p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 ⊆ window
    | .inr _ => True) then
    firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites i S m else 0

/-- The complex kernel in eq. (5.10) [`eq:source-marked-norm`], including its marked
scalar terms and its unmarked finite-volume constant. -/
noncomputable def firstBulkWindowTaylorKernel {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) : ℂ :=
  ∑' i, firstBulkWindowTaylorSummand input coefficient L T D ζ radius sites window i S m

/-- The coefficient extracted in any containing output window is the
previous physical Taylor summand, with no change of coefficients. -/
theorem firstBulkWindowTaylorSummand_eq_window
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (n : ℕ)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites n)
    (m : FirstBulkSourceMultiIndex) :
    firstBulkWindowTaylorSummand (firstSourceFiniteInputMap J)
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
      L T D ζ radius sites window i S m =
    firstBulkWindowTaylorTerm Q L T D ζ radius 1 (firstTreeWindowSite sites n)
      twist J window i (firstTreeWindowLabels sites n S) m := by
  unfold firstBulkWindowTaylorSummand firstBulkGlobalTaylorCoefficient firstBulkWindowTaylorTerm
  simp only [firstBulkInputFootprint_subset_iff,
    firstSourceGlobalCoefficient_eq_window _ _ L T D ζ radius 1 sites n i S hS,
    firstSourceGlobalWindowCoefficient,firstSourceCombinedSeriesTerm_coordinate,
    firstSourceInteractionWindowCoefficient,firstSourceInteractionWindowInputSet,
    firstSourceWindowInputSet,Set.mem_setOf_eq,firstSourceFiniteInputMap]
  have hpred : (∀ v, (match firstSourceFiniteInputMap J (i.2 v) with
      | .inl p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 ⊆ window
      | .inr _ => True)) ↔
      (∀ v, (match i.2 v with
      | .inl p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 ⊆ window
      | .inr _ => True)) := by
    apply forall_congr'
    intro v
    cases i.2 v <;> rfl
  simp only [firstSourceFiniteInputMap] at hpred
  simp only [hpred]
  split_ifs <;> try contradiction
  all_goals simp

/-- Field-degree scaling is exact for the physical Taylor summand. -/
theorem firstBulkGlobalTaylorCoefficient_norm_scale {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c : {x : ℝ // 0 < x})
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex P)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :
    ‖firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius c.val sites i S m‖ =
      ‖firstBulkGlobalTaylorCoefficient input coefficient L T D ζ radius 1 sites i S m‖*c.val^S.card := by
  unfold firstBulkGlobalTaylorCoefficient
  rw [firstSourceGlobalCoefficient_scale input coefficient L T D ζ radius c.val sites i S]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c.property]
  ring

/-- Exhaustion and the original absolute cumulant bound imply the
source-location norm bound on one actual finite-window Taylor kernel. -/
theorem firstBulkWindowTaylorKernel_bound_of_marked {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (δ : ℝ≥0∞)
    (hbound : ∀ n (root : FieldOccurrence),
      (∑' i : FirstTreeInputTupleIndex P, ∑' m : FirstBulkSourceMultiIndex,
        ENNReal.ofReal ((ρ : ℝ)^firstBulkSourceDegree m) *
        firstBulkMarkedPolynomialNorm
          ((firstBulkTupleTaylorCoefficient (input ∘ i.2) m : ℂ) •
            firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) (m.support.biUnion firstBulkSourceEdgeOccurrences) a.val root) ≤ δ) :
    firstBulkSourceMarkedNorm
      (firstBulkWindowTaylorKernel input coefficient L T D ζ radius sites window) a c ρ ≤ δ := by
  apply (firstBulkSourceMarkedNorm_tsum_le
    (firstBulkWindowTaylorSummand input coefficient L T D ζ radius sites window) a c ρ).trans
  apply iSup_le
  intro root
  apply le_trans _ (firstBulkGlobalTaylorCoefficient_absolute_bound input coefficient L T D ζ
    radius c.val a.val sites ρ δ root (fun n => hbound n root))
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.tsum_le_tsum
  intro S
  apply ENNReal.tsum_le_tsum
  intro m
  by_cases hr : root ∈ firstBulkSourceMarkedSupport S m
  · simp only [hr,ite_true]
    rw [firstBulkGlobalTaylorCoefficient_norm_scale]
    unfold firstBulkWindowTaylorSummand
    split_ifs
    · exact le_rfl
    · simp
  · simp only [hr,ite_false,le_refl]

end TiltedIsing.Impl.RG
