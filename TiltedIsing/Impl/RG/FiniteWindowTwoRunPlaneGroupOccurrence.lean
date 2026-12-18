-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunPerGroupOccurrence
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import Mathlib.Tactic

/-! # Apply the occurrence-group telescope to selected plane rows

This module specializes the accepted shape-limit construction to the selected plane
occurrence measures. The full plane rows, their displacement map, and the full setwise shape limit
are fixed by the selected contract. The pure rows, their setwise shape limit, and the
mass/finiteness bounds for both subseries remain explicit proof inputs (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; per-group occurrence, Block A).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "P" => ReferenceSamplingPlane
local notation "Y" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)
local notation "Colour" => (Fin 2 → Fin 3)
local notation "Occ" => SelectedP180ShapeHistory

/-- The actual selected plane occurrence measure in the two-source channel. -/
def selectedPlaneRunOccurrenceMeasure
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State) (j : ℕ) :
    Occ → Colour → ComplexMeasure Y := fun o col =>
      selectedP180PlaneOccurrenceTerm D g j
        (PlaneContract.prepared D g j (V j)) col (.inr 1) o

/-- Finite total occurrence variation, in the shape-then-Wick enumeration used by Block A. -/
def p180OccurrenceFamilyVariationMassFinite
    (A : Occ → Colour → ComplexMeasure Y) : Prop :=
  ∀ col, (∑' d : SelectedP180ScalarShape, ∑ H : SelectedP180WickOccurrence d,
    (A ⟨d, H⟩ col).variation Set.univ) ≠ ⊤

/-- Extract the pair-group conclusion while keeping the finite group itself as the output. -/
theorem p180PairGroups_of_shapeLimits
    {X : Type} [MeasurableSpace X] [AddZeroClass X] {n : ℕ}
    [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → P) (hp : Measurable pos) (τ : Occ → Colour → Fin n)
    (π : Y → X) (hπ : Measurable π) (b : ℂ)
    (A C : Occ → Colour → ComplexMeasure Y) (M N : Colour → ComplexMeasure X)
    (hM : ∀ c, IsFiniteMeasure (M c).variation)
    (hN : ∀ c, IsFiniteMeasure (N c).variation)
    (ha : p180OccurrenceFamilyVariationMassFinite A)
    (hc : p180OccurrenceFamilyVariationMassFinite C)
    (cut : ℕ → Finset SelectedP180ScalarShape)
    (hex : Tendsto cut atTop atTop)
    (la : ∀ c S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m,
        (∑ H : SelectedP180WickOccurrence d, A ⟨d, H⟩ c) (π ⁻¹' S))
      atTop (𝓝 (M c S)))
    (lc : ∀ c S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m,
        (∑ H : SelectedP180WickOccurrence d, C ⟨d, H⟩ c) (π ⁻¹' S))
      atTop (𝓝 (N c S))) :
    ∃ G : Packet9ScalarGroups 1 X, G.count = n ∧
      ∀ k c, pairGroupHasSum G c k (p180Read pos (M c) k) (p180Read pos (N c) k) := by
  obtain ⟨R, hDensity, hCount, hSetwise, hFourier, hPair⟩ :=
    p180Shell_of_shapeLimits pos hp τ π hπ b A C M N hM hN ha hc cut hex la lc
  exact ⟨p180Groups pos hp R, rfl, hPair⟩

/-- Convert the selected plane contract's full occurrence sum into the finite shape limits used
by Block A. The position parameterization is the physical displacement from the plane
contract, and the factor is its two-source `s² / 2` normalization. -/
theorem selectedPlaneFullShapeLimits_of_step
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State) (j : ℕ)
    (π : Y → P) (b : ℂ) (hπ : Measurable π)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hcut : Tendsto cut atTop atTop)
    (hStep : PlaneContract.setwiseStep D g V) :
    ∀ col S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m, ∑ H : SelectedP180WickOccurrence d,
        selectedP180PlaneOccurrenceTerm D g j
          (PlaneContract.prepared D g j (V j)) col (.inr 1) ⟨d, H⟩ (π ⁻¹' S))
      atTop (𝓝 ((b • ((V j 0 2 Fin.elim0 col).map π)) S)) := by
  intro col S hS
  have hraw := hStep.2 j (π ⁻¹' S) (hπ hS) col
  have hshape : HasSum (fun d : SelectedP180ScalarShape =>
      ∑ H : SelectedP180WickOccurrence d,
        selectedP180PlaneOccurrenceTerm D g j
          (PlaneContract.prepared D g j (V j)) col (.inr 1) ⟨d, H⟩ (π ⁻¹' S))
      (V j 0 2 Fin.elim0 col (π ⁻¹' S)) :=
    hraw.sigma (fun d => hasSum_fintype fun H =>
      selectedP180PlaneOccurrenceTerm D g j
        (PlaneContract.prepared D g j (V j)) col (.inr 1) ⟨d, H⟩ (π ⁻¹' S))
  have ht : Tendsto (fun s : Finset SelectedP180ScalarShape =>
      ∑ d ∈ s, ∑ H : SelectedP180WickOccurrence d,
        selectedP180PlaneOccurrenceTerm D g j
          (PlaneContract.prepared D g j (V j)) col (.inr 1) ⟨d, H⟩ (π ⁻¹' S))
      atTop (𝓝 (V j 0 2 Fin.elim0 col (π ⁻¹' S))) := hshape
  have ht' := (ht.comp hcut).const_mul b
  have htarget : b * V j 0 2 Fin.elim0 col (π ⁻¹' S) =
      (b • ((V j 0 2 Fin.elim0 col).map π)) S := by
    simp [VectorMeasure.map_apply _ hπ hS, smul_apply, smul_eq_mul]
  have hsource : Tendsto (fun m => b * ∑ d ∈ cut m, ∑ H : SelectedP180WickOccurrence d,
      selectedP180PlaneOccurrenceTerm D g j
        (PlaneContract.prepared D g j (V j)) col (.inr 1) ⟨d, H⟩ (π ⁻¹' S))
      atTop (𝓝 (b * V j 0 2 Fin.elim0 col (π ⁻¹' S))) := by
    simpa only [Function.comp_def] using ht'
  rw [htarget] at hsource
  exact hsource

/-- Turn a pure occurrence HasSum into the same finite shape limits. The pure row and endpoint are
parameters so the lemma can be reused once the local line and determinant marks are identified. -/
theorem selectedPlanePureShapeLimits_of_setwise
    (C : Occ → Colour → ComplexMeasure Y) (Pure : Colour → ComplexMeasure Y)
    (π : Y → P) (b : ℂ) (hπ : Measurable π)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hcut : Tendsto cut atTop atTop)
    (hPureSetwise : ∀ col S, MeasurableSet S → HasSum (fun o : Occ => C o col S) (Pure col S)) :
    ∀ col S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m, ∑ H : SelectedP180WickOccurrence d,
        C ⟨d, H⟩ col (π ⁻¹' S))
      atTop (𝓝 ((b • ((Pure col).map π)) S)) := by
  intro col S hS
  have hraw := hPureSetwise col (π ⁻¹' S) (hπ hS)
  have hshape : HasSum (fun d : SelectedP180ScalarShape =>
      ∑ H : SelectedP180WickOccurrence d, C ⟨d, H⟩ col (π ⁻¹' S))
      (Pure col (π ⁻¹' S)) :=
    hraw.sigma (fun d => hasSum_fintype fun H => C ⟨d, H⟩ col (π ⁻¹' S))
  have ht : Tendsto (fun s : Finset SelectedP180ScalarShape =>
      ∑ d ∈ s, ∑ H : SelectedP180WickOccurrence d, C ⟨d, H⟩ col (π ⁻¹' S))
      atTop (𝓝 (Pure col (π ⁻¹' S))) := hshape
  have ht' := (ht.comp hcut).const_mul b
  have htarget : b * Pure col (π ⁻¹' S) = (b • ((Pure col).map π)) S := by
    simp [VectorMeasure.map_apply _ hπ hS, smul_apply, smul_eq_mul]
  have hsource : Tendsto (fun m => b * ∑ d ∈ cut m, ∑ H : SelectedP180WickOccurrence d,
      C ⟨d, H⟩ col (π ⁻¹' S))
      atTop (𝓝 (b * Pure col (π ⁻¹' S))) := by
    simpa only [Function.comp_def] using ht'
  rw [htarget] at hsource
  exact hsource

/-- Instantiate Block A on the selected two-source plane occurrence measures.

The full finite shape limits come from `PlaneContract.setwiseStep`; the pure finite shape limits
come from the supplied pure occurrence identity. The result uses one finite group, with every
selected occurrence assigned to it. The pure occurrence formula, both absolute-mass bounds, and
finite endpoint variations are the remaining plane-side inputs (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem selectedPlaneOccurrenceGroups_of_inputs
    [MeasurableSingletonClass P] [MeasurableAdd₂ P]
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : PlaneContract.State) (j : ℕ)
    (hStep : PlaneContract.setwiseStep D g V)
    (C : Occ → Colour → ComplexMeasure Y) (Pure : Colour → ComplexMeasure Y)
    (cut : ℕ → Finset SelectedP180ScalarShape) (hcut : Tendsto cut atTop atTop)
    (hFullMass : p180OccurrenceFamilyVariationMassFinite
      (selectedPlaneRunOccurrenceMeasure D g V j))
    (hPureMass : p180OccurrenceFamilyVariationMassFinite C)
    (hPureFinite : ∀ col,
      IsFiniteMeasure ((
        (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
          (Pure col).map (PlaneContract.displacement D)).variation))
    (hPureSetwise : ∀ col S, MeasurableSet S →
      HasSum (fun o : Occ => C o col S) (Pure col S))
    (hFullFinite : ∀ col,
      IsFiniteMeasure ((
        (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
          (V j 0 2 Fin.elim0 col).map (PlaneContract.displacement D)).variation)) :
    ∃ G : Packet9ScalarGroups 1 P, G.count = 1 ∧
      ∀ k col, pairGroupHasSum G col k
        (p180Read id ((((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
          ((V j 0 2 Fin.elim0 col).map (PlaneContract.displacement D))) k)
        (p180Read id ((((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
          ((Pure col).map (PlaneContract.displacement D))) k) := by
  let π := PlaneContract.displacement D
  let b : ℂ := (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)
  let A := selectedPlaneRunOccurrenceMeasure D g V j
  let M : Colour → ComplexMeasure P := fun col => b • ((V j 0 2 Fin.elim0 col).map π)
  let N : Colour → ComplexMeasure P := fun col => b • ((Pure col).map π)
  have hπ : Measurable π :=
    (PlaneContract.physical D).continuous.measurable.comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hLa : ∀ col S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m,
        (∑ H : SelectedP180WickOccurrence d, A ⟨d, H⟩ col) (π ⁻¹' S))
      atTop (𝓝 (M col S)) := by
    intro col S hS
    simpa only [A, selectedPlaneRunOccurrenceMeasure, M,
      FunLike.coe_sum, Finset.sum_apply] using
      selectedPlaneFullShapeLimits_of_step D g V j π b hπ cut hcut hStep col S hS
  have hLc : ∀ col S, MeasurableSet S → Tendsto
      (fun m => b * ∑ d ∈ cut m,
        (∑ H : SelectedP180WickOccurrence d, C ⟨d, H⟩ col) (π ⁻¹' S))
      atTop (𝓝 (N col S)) := by
    intro col S hS
    simpa only [N, FunLike.coe_sum, Finset.sum_apply] using
      selectedPlanePureShapeLimits_of_setwise C Pure π b hπ cut hcut hPureSetwise col S hS
  obtain ⟨G, hCount, hPair⟩ := p180PairGroups_of_shapeLimits
    (pos := id) (hp := measurable_id) (τ := fun _ _ => (0 : Fin 1))
    (π := π) (hπ := hπ) (b := b) (A := A) (C := C) (M := M) (N := N)
    (hM := hFullFinite) (hN := hPureFinite) (ha := hFullMass) (hc := hPureMass)
    (cut := cut) (hex := hcut) (la := hLa) (lc := hLc)
  refine ⟨G, hCount, ?_⟩
  simpa only [M, N] using hPair

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
