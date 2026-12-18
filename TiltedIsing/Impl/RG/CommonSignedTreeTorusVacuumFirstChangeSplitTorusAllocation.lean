-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumEndpointIncidence
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularPrincipal
import Mathlib.Tactic

/-! # Endpoint amplitudes at incident torus source allocations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- At every incident allocation the source direction supplies a unit
factor on each labelled occurrence. This applies to a free source edge
and to arbitrarily many labels projecting to the same orbit. -/
theorem physicalVacuumAllocatedAmplitude_eq_base_of_incident
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E) (owner : Fin m → Fin k)
    (p : Fin k → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hi : VacuumTorusAllocationIncident e owner p) (v : Fin k) :
    sourceDirectionalDerivative (sourceAllocatedDirections owner (fun j => Pi.single (e j) (1 : ℂ)) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (p v)) 0 =
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (p v)) *
        torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y (p v) := by
  classical
  let vs := sourceAllocatedDirections owner e v
  have hmem (u : E) : u ∈ vs ↔ ∃ j, owner j = v ∧ e j = u := by
    constructor
    · intro hm
      obtain ⟨⟨i,x⟩,hm,hx⟩ := List.mem_filterMap.mp hm
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
      simp only [Prod.mk.injEq] at hj
      rcases hj with ⟨rfl,rfl⟩
      by_cases h : owner j = v
      · exact ⟨j,h, by simpa [h] using hx⟩
      · simp [h] at hx
    · rintro ⟨j,rfl,rfl⟩
      exact List.mem_filterMap.mpr ⟨(owner j,e j),List.mem_ofFn.mpr ⟨j,rfl⟩,by simp⟩
  have hop : ¬ (torusFirstTreesPureSource (p v) = true ∧ vs = []) := by
    rintro ⟨hp,hvs⟩
    obtain ⟨j,hj⟩ := hi.2 v hp
    have h := (hmem (e j)).mpr ⟨j,hj,rfl⟩
    simp [hvs] at h
  have hprod : (vs.map (fun u => if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge u.val) ∈
      torusFirstTreesInputSourceEdges (p v) then (1 : ℂ) else 0)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,hj,rfl⟩ := (hmem u).mp hu
    have hm : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) ∈
        torusFirstTreesInputSourceEdges (p v) := hj ▸ hi.1 j
    exact ite_eq_left hm
  have he := allocatedDirections_map owner e (fun u : E => Pi.single u (1 : ℂ)) v
  change vs.map (fun u : E => Pi.single u (1 : ℂ)) =
    sourceAllocatedDirections owner (fun j => Pi.single (e j) (1 : ℂ)) v at he
  rw [← he]
  rw [physicalTorusOuterAmplitude_directional_eq_incidence D β ξ hT cut y (p v) vs]
  rw [if_neg hop, hprod, mul_one]

end TiltedIsing.Impl.RG.Packet3

