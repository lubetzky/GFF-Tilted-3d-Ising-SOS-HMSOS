-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedGeometry
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareRows
import TiltedIsing.Impl.RG.BulkFirstStepMarkedExternal
import Mathlib.Tactic

/-! # The source-rooted bare mass in finite planar windows -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The signed planar singleton has a common bound on every finite output
window, retaining both original source incidences in the tree length
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_singleton_rootedWindow_le
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ) (hc : 0 ≤ c)
    (E : TorusFirstTreesPlanarSourceEdge) (sites : ℕ ≃ HexCoord) (d : ℕ)
    (V : Finset (Finset (Fin (2 * d)))) (hne : ∀ U ∈ V, U.Nonempty)
    (a : ℝ) (ha : 0 ≤ a) (haC : 2 * a ≤ C.externalExponent) :
    let b := torusFirstTreesBulkOccurrence E.val.1
    let w := torusFirstTreesBulkOccurrence E.val.2
    let output := firstTreeWindowOutput sites d
    let site := firstTreeWindowSite sites d
    (∑ U ∈ V, ‖torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U
      ⟨0, fun _ => .inr E⟩‖ * Real.exp (a * anchoredTreeLength
        (torusFirstTreesSourceOccurrenceSupport E ∪ U.image output))) ≤
      ‖rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val‖ *
        (Real.exp (2 * a * occurrenceEdgeCost b w) *
          (c * (2 * Real.exp (2 * a) * C.externalMass)) ^ 2) := by
  classical
  intro b w output site
  let S : Fin 1 → SelectedPatchSupport 1 0 := fun _ => firstSourceFreePatch E.toFirstSourceEdge
  let ext := firstStepFamilyPatchOriginalExternal S K q c site
  let v : Fin 2 → GeneratorSpace d := ![ext (⟨0, 0⟩, true), ext (⟨0, 0⟩, false)]
  let centers : Fin 2 → FieldOccurrence := ![w, b]
  let plan := FirstTreeTraversalPlan.join (.point b) (.point w)
  let marks := torusFirstTreesSourceOccurrenceSupport E
  let weight (U : Finset (Fin (2*d))) :=
    Real.exp (a * anchoredTreeLength (marks ∪ U.image output))
  let row (i : Fin 2) (j : Fin (2*d)) :=
    Real.exp (2 * a * occurrenceEdgeCost (centers i) (output j))
  have hmarks : marks ⊆ plan.support := by
    simp [marks, torusFirstTreesSourceOccurrenceSupport, plan, b, w, FirstTreeTraversalPlan.support]
  have hcenters (i : Fin 2) : centers i ∈ plan.support := by
    fin_cases i <;> simp [centers, plan, FirstTreeTraversalPlan.support]
  have hcost : plan.cost = occurrenceEdgeCost b w := by
    simp [plan, FirstTreeTraversalPlan.cost, FirstTreeTraversalPlan.root]
  have hcover (f : Fin 2 → Fin (2*d)) :
      weight (Finset.univ.image f) ≤
        Real.exp (2 * a * occurrenceEdgeCost b w) * ∏ i, row i (f i) := by
    rw [← hcost]
    exact firstBulkMarkedAssignment_weight plan marks hmarks centers output hcenters a ha f
  let Q := 2 * Real.exp (2 * a) * C.externalMass
  let scale : Fin 2 → ℝ := ![c * Real.sqrt C.scale, c / Real.sqrt C.scale]
  have hB := congrArg Prod.fst E.toFirstSourceEdge_projects
  have hW := congrArg Prod.snd E.toFirstSourceEdge_projects
  change blackVertex E.toFirstSourceEdge.1 = E.val.1 at hB
  change whiteVertex (honeycombNeighborCoord E.toFirstSourceEdge.1 E.toFirstSourceEdge.2) =
    E.val.2 at hW
  have hinj : Function.Injective site := fun _ _ h => Fin.ext (sites.injective h)
  have hrow (i : Fin 2) :
      (∑ j : Fin (2*d), ‖v i j‖ * row i j) ≤ scale i * Q := by
    fin_cases i
    · have h := firstStepFamilyPatchOriginalExternal_weighted_budget K q S (⟨0, 0⟩, true)
        site hinj (show 0 ≤ 2 * a by positivity) haC hc
      simpa [v, ext, row, centers, scale, Q, w, torusFirstTrees_bulkOccurrence_coordinate_eq_planar,
        firstTreePlanarOccurrence, ← hW, whiteVertex, S, firstSourceFreePatch,
        firstTreePatchLegScale, output, site, firstTreeWindowOutput_coordinate,
        occurrenceEdgeCost] using h
    · have h := firstStepFamilyPatchOriginalExternal_weighted_budget K q S (⟨0, 0⟩, false)
        site hinj (show 0 ≤ 2 * a by positivity) haC hc
      simpa [v, ext, row, centers, scale, Q, b, torusFirstTrees_bulkOccurrence_coordinate_eq_planar,
        firstTreePlanarOccurrence, ← hB, blackVertex, S, firstSourceFreePatch,
        firstTreePatchLegScale, output, site, firstTreeWindowOutput_coordinate,
        occurrenceEdgeCost] using h
  have hprod : (∏ i : Fin 2, ∑ j : Fin (2*d), ‖v i j‖ * row i j) ≤
      (c * Q)^2 := by
    calc
      _ ≤ ∏ i : Fin 2, scale i * Q := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
        (fun i _ => hrow i)
      _ = _ := by
        have hs : 0 < Real.sqrt C.scale := Real.sqrt_pos.2 C.scale_pos
        simp only [Fin.prod_univ_two, scale, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
  exact (torusFirstTrees_movingMarkedPlanarTerm_singleton_weighted_le A β ξ K q L M c E site
    V hne weight (fun _ => (Real.exp_pos _).le) row _ hcover).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le) (norm_nonneg _))

end TiltedIsing.Impl.RG
