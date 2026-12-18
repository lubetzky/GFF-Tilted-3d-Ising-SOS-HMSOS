-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockReadback
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestriction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation

/-! # Nonempty pattern supports of the actual auxiliary gas -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "ref" => auxiliaryReference S₀

/-- A reference mark's contact incidence belongs to its own reference footprint. -/
theorem auxiliaryReferenceMark_incidence_mem (m : AuxiliaryReferenceMark U s) :
    m.2.val ∈ auxiliaryReferenceMarkFootprint U s m := by
  let p := m.2.val
  let e := U.auxiliaryPlaquetteEquiv s
  let b := InterfaceCylinderPlaquette.liftOne S₀ (e p)
  have href : p ∈ interfacePerturbedContactFaces U s ref := (Finset.mem_inter.mp m.2.2).1
  have hcarrier : p ∈ U.family.carrier (some s) m.1 := (Finset.mem_inter.mp m.2.2).2
  have hb : interfaceCylinderPlaquetteProjection S₀ b = e p :=
    interfaceCylinderPlaquetteProjection_liftOne S₀ (e p)
  let q : OrientedReferenceFace := (b, ref b.1)
  have hcarrier' : e.symm (interfaceCylinderPlaquetteProjection S₀ b) ∈ U.family.carrier (some s) m.1 := by
    rw [hb, Equiv.symm_apply_apply]
    exact hcarrier
  have htriangle : (plaquetteEdge b.1 b.2).1 ∈ projectedPlaquetteTriangles b := by
    simp [projectedPlaquetteTriangles]
  have hhit := auxiliaryFace_meets_label U s q b m.1 hcarrier' htriangle
  change interfacePlaquetteMeetsProjectedCarrier U (some s)
    (e.symm (interfaceCylinderPlaquetteProjection S₀ b)) m.1 at hhit
  rw [hb, Equiv.symm_apply_apply] at hhit
  exact Finset.mem_image.mpr ⟨⟨p, href⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hhit⟩, rfl⟩

/-- Every isolated actual block in an active sector contributes a reference face. -/
theorem auxiliaryNormalizedBlockFootprint_nonempty
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (B : AuxiliaryNormalizedBlock S₀) :
    (auxiliaryNormalizedBlockFootprint U s B).Nonempty := by
  let X := B.val
  have hU : Finset.univ ∈ auxiliaryHistoryExpandedComponents X :=
    cast (congrArg (fun F => Finset.univ ∈ F) B.2.symm) (Finset.mem_singleton_self _)
  obtain ⟨C, _⟩ := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1 _ hU).1
  obtain ⟨c, hc⟩ := auxiliaryRestrictedInterface_changed_some X hS (fun _ => True) C trivial
  let b : Bond := (c, 0)
  let v := (plaquetteEdge b.1 b.2).1
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S₀ v
  have hv : v ∈ cubeProjectionTriangles c := (plaquette_firstTriangle_mem_both_endpoints b).1
  obtain ⟨D, _, hD⟩ := auxiliaryRestrictedInterface_changedCube_mem_footprint X _ c hc hq hvq hv
  have hm : cylOrientedFace (auxiliaryPeriodMap S₀) q ∈ auxiliaryHistoryExpandedFaces B.val :=
    Finset.mem_biUnion.mpr ⟨D, Finset.mem_univ _, hD⟩
  exact (show (auxiliaryHistoryExpandedFaces B.val).Nonempty from ⟨_, hm⟩).image _

variable (t : ℝ)

local notation "gas" => auxiliaryNormalizedGasData U s t

/-- Every object of the active normalized gas has nonempty reference support. -/
theorem auxiliaryNormalizedGas_object_foot_nonempty
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (o : (gas).Obj) :
    ((gas).foot o).Nonempty := by
  rcases o with B | ⟨x, J⟩
  · exact auxiliaryNormalizedBlockFootprint_nonempty U s hS B
  · rcases x with m | x
    · exact ⟨m.2.val, auxiliaryReferenceMark_incidence_mem U s m⟩
    · obtain ⟨B, hB⟩ := J.2.1
      obtain ⟨p, _, hp⟩ := Finset.not_disjoint_iff.mp (J.2.2 B hB)
      exact ⟨p, hp⟩

/-- A normalized overlap group has a nonempty reference pattern. -/
theorem auxiliaryNormalizedGas_group_pattern_nonempty
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (g : (gas).Config) (hg : IsGroup (gas).ov g) :
    ((gas).pattern g).Nonempty := by
  obtain ⟨o, ho⟩ := Finsupp.support_nonempty_iff.mpr hg.1
  obtain ⟨p, hp⟩ := auxiliaryNormalizedGas_object_foot_nonempty U s t hS o
  exact ⟨p, Finset.mem_biUnion.mpr ⟨o, ho, hp⟩⟩

/-- Different members of a compatible auxiliary gas family give different reference patterns. -/
theorem auxiliaryNormalizedGas_family_pattern_injOn
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (F : Finset (gas).Config)
    (hF : ValidFamily (gas).ov F) :
    Set.InjOn (gas).pattern (↑F : Set _) :=
  pattern_injOn_family (gas) F hF (fun g hg =>
    auxiliaryNormalizedGas_group_pattern_nonempty U s t hS g (hF.1 g hg))

end
end TiltedIsing.Impl.Interface
