-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutput
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkWeightTransport
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputTail
public import TiltedIsing.Impl.RG.FirstSourcesGlobalKernel
import Mathlib.Tactic

/-! # Global planar coefficients and their finite physical windows -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers

/-- Use physical color and coordinates for the common output carrier. -/
@[expose] def torusFirstTreesBulkField (x : FieldOccurrence) : HexVertex :=
  (torusFirstStepModeCoordinates.symm (-x.2), x.1 == 1)

/-- The common output chart is the actual planar window in physical
coordinates. -/
theorem torusFirstTrees_bulkOutput_window (sites : ℕ ≃ HexCoord) (d : ℕ) :
    torusFirstTreesBulkOutput (firstTreeWindowSite sites d) =
      torusFirstTreesBulkField ∘ firstTreeWindowOutput sites d := by
  funext j
  apply Prod.ext
  · simp only [torusFirstTreesBulkOutput,torusFirstTreesPlanarChartOutput,
      torusFirstTreesBulkField,Function.comp_def,firstTreeWindowOutput_coordinate]
  · by_cases h : j.val < d
    · have hh : ¬d ≤ j.val := by omega
      simp [torusFirstTreesBulkOutput,torusFirstTreesPlanarChartOutput,torusFirstTreesBulkField,
        Function.comp_def,firstTreeWindowOutput,h,hh]
    · have hh : d ≤ j.val := by omega
      simp [torusFirstTreesBulkOutput,torusFirstTreesPlanarChartOutput,torusFirstTreesBulkField,
        Function.comp_def,firstTreeWindowOutput,h,hh]

theorem torusFirstTrees_bulkField_injOn :
    Set.InjOn torusFirstTreesBulkField {x : FieldOccurrence | x.1 = 0 ∨ x.1 = 1} := by
  intro x hx y hy h
  apply Prod.ext
  · have h' := congrArg Prod.snd h
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp_all [torusFirstTreesBulkField]
  · exact neg_injective (torusFirstStepModeCoordinates.symm.injective (congrArg Prod.fst h))

theorem torusFirstTrees_bulkOutput_window_inj (sites : ℕ ≃ HexCoord) (d : ℕ) :
    Function.Injective (torusFirstTreesBulkOutput (firstTreeWindowSite sites d)) := by
  rw [torusFirstTrees_bulkOutput_window]
  intro i j h
  apply firstTreeWindowOutput_injective
  have hr (u : Fin (2*d)) : (firstTreeWindowOutput sites d u).1 = 0 ∨
      (firstTreeWindowOutput sites d u).1 = 1 := by
    unfold firstTreeWindowOutput
    split <;> simp
  exact torusFirstTrees_bulkField_injOn (hr i) (hr j) h

/-- All finite families of physical output supports have a single
containing ordered planar window. -/
theorem torusFirstTrees_bulkFiniteOutputs_inWindow
    (sites : ℕ ≃ HexCoord) (B : Finset (Finset FieldOccurrence))
    (hB : ∀ S ∈ B, FirstTreePhysicalSupport S) :
    ∃ d : ℕ, ∀ S ∈ B, S ⊆ firstTreeWindowSupport sites d := by
  let S₀ := B.biUnion id
  have hS₀ : FirstTreePhysicalSupport S₀ := by
    intro x hx
    obtain ⟨S,hS,hm⟩ := Finset.mem_biUnion.mp hx
    exact hB S hS x hm
  exact ⟨firstTreeSupportWindowSize sites S₀, fun S hS x hx =>
    firstTreePhysicalSupport_subset_window sites S₀ hS₀ (Finset.mem_biUnion.mpr ⟨S,hS,hx⟩)⟩

/-- The global planar coefficient is the literal unsplit connected
expansion in the original weighted source fields. -/
@[expose] noncomputable def torusFirstTreesBulkPlanarEffective
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ) (c : ℝ)
    (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) : ℂ :=
  ∑' i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput,
    firstSourceGlobalCoefficient (fun p => p.combined false)
      (TorusFirstTreesPlanarInput.fullCoefficient A β ξ cut.cutoff.weights F source)
      L M cut.cutoff cut.profile.toFun cut.cutoff.d.1 c sites i S

theorem torusFirstTrees_bulkPlanarEffective_eq_window
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ) (c : ℝ)
    (sites : ℕ ≃ HexCoord) (n : ℕ) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    torusFirstTreesBulkPlanarEffective A β ξ cut L M F source c sites S =
      ∑' i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput,
        torusFirstTreesPlanarKernelTerm A β ξ cut L M F source c
          (firstTreeWindowSite sites n) (firstTreeWindowLabels sites n S) i := by
  unfold torusFirstTreesBulkPlanarEffective
  apply tsum_congr
  intro i
  rw [firstSourceGlobalCoefficient_eq_window _ _ _ _ _ _ _ _ _ _ _ _ hS]
  unfold firstSourceGlobalWindowCoefficient
  rw [firstSourceCombinedSeriesTerm_coordinate]
  rfl

end TiltedIsing.Impl.RG
