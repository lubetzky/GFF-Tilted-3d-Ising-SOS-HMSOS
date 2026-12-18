-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsSectorLaw
public import TiltedIsing.Impl.Lozenge.TorusMatching
public import TiltedIsing.Impl.Transfer.LiftGeometry

/-!
# Height observable for coefficient-RG torus laws

The exact-sector law is carried on labelled edge orbits. This module converts
that carrier to the existing quotient-matching and rooted-height carriers, so
the frozen `ConvergesLocally` interface can be used without a second matching
encoding (Theorem 5.1 [`thm:coefficient-rg`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open Classical

noncomputable section

local instance coefficientRgHeightVerticesFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

/-- A perfect edge-orbit matching has an edge incident to each quotient
triangle, by the full-support clause of its carrier (Definition 4.3 [`def:rg-admissible`]). -/
theorem rgTorusPerfectMatching_incident_edge_exists {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    ∃ e : RGTorusEdgeOrbit T, e ∈ M.1 ∧ v ∈ rgTorusEdgeOrbitSupport e := by
  have hv := M.2.2 v
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  exact ⟨e, he, hve⟩

/-- Two edges of one perfect matching incident to the same triangle are
equal: otherwise endpoint disjointness is contradicted (Definition 4.3 [`def:rg-admissible`]). -/
theorem rgTorusPerfectMatching_incident_edge_unique {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    {e f : RGTorusEdgeOrbit T} (he : e ∈ M.1) (hf : f ∈ M.1)
    {v : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hve : v ∈ rgTorusEdgeOrbitSupport e)
    (hvf : v ∈ rgTorusEdgeOrbitSupport f) : e = f := by
  by_contra hne
  have hdisj := M.2.1 e he f hf hne
  exact (Finset.disjoint_left.mp hdisj) hve hvf

/-- Choose the unique labelled edge of a perfect matching incident to a
quotient triangle. The value is independent of the choice by
`rgTorusPerfectMatching_incident_edge_unique`. -/
@[expose] def rgTorusPerfectMatchingIncidentEdge {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) : RGTorusEdgeOrbit T :=
  Classical.choose (rgTorusPerfectMatching_incident_edge_exists M v)

theorem rgTorusPerfectMatchingIncidentEdge_mem {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    rgTorusPerfectMatchingIncidentEdge M v ∈ M.1 ∧
      v ∈ rgTorusEdgeOrbitSupport (rgTorusPerfectMatchingIncidentEdge M v) :=
  Classical.choose_spec (rgTorusPerfectMatching_incident_edge_exists M v)

/-- Read the direction of the edge incident to a triangle. -/
@[expose] def rgTorusPerfectMatchingOrientationAt {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) : Fin 3 :=
  (rgTorusPerfectMatchingIncidentEdge M v).2

private theorem rgTorusPerfectMatchingIncidentEdge_whiteEndpoint {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis))
    (hv : v.2 = false) :
    rgTorusEdgeWhiteEndpoint (rgTorusPerfectMatchingIncidentEdge M v) = v := by
  have hmem := (rgTorusPerfectMatchingIncidentEdge_mem M v).2
  have hsplit : v = (rgTorusPerfectMatchingIncidentEdge M v).1.1 ∨
      v = rgTorusEdgeWhiteEndpoint (rgTorusPerfectMatchingIncidentEdge M v) := by
    simpa [rgTorusEdgeOrbitSupport] using hmem
  rcases hsplit with hblack | hwhite
  · have hc := congrArg Prod.snd hblack
    have hcolor : (rgTorusPerfectMatchingIncidentEdge M v).1.1.2 = true :=
      (rgTorusPerfectMatchingIncidentEdge M v).1.2
    simp [hv, hcolor] at hc
  · exact hwhite.symm

private theorem rgTorusPerfectMatchingIncidentEdge_blackEndpoint {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis))
    (hv : v.2 = true) :
    (rgTorusPerfectMatchingIncidentEdge M v).1.1 = v := by
  have hmem := (rgTorusPerfectMatchingIncidentEdge_mem M v).2
  have hsplit : v = (rgTorusPerfectMatchingIncidentEdge M v).1.1 ∨
      v = rgTorusEdgeWhiteEndpoint (rgTorusPerfectMatchingIncidentEdge M v) := by
    simpa [rgTorusEdgeOrbitSupport] using hmem
  rcases hsplit with hblack | hwhite
  · exact hblack.symm
  · have hc := congrArg Prod.snd hwhite
    have hcolor : (rgTorusPerfectMatchingIncidentEdge M v).1.1.2 = true :=
      (rgTorusPerfectMatchingIncidentEdge M v).1.2
    simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, hv, hcolor] at hc

private theorem rgTorusPerfectMatchingIncidentEdge_neighbor {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    quotientNeighbor (rgPeriodLattice T.basis) v
        (rgTorusPerfectMatchingOrientationAt M v) =
      let e := rgTorusPerfectMatchingIncidentEdge M v
      if v.2 then rgTorusEdgeWhiteEndpoint e else e.1.1 := by
  rcases v with ⟨q, b⟩
  cases b
  · let e := rgTorusPerfectMatchingIncidentEdge M (q, false)
    have hw := rgTorusPerfectMatchingIncidentEdge_whiteEndpoint M (q, false) rfl
    change quotientNeighbor (rgPeriodLattice T.basis) (q, false) e.2 = e.1.1
    calc
      quotientNeighbor (rgPeriodLattice T.basis) (q, false) e.2 =
          quotientNeighbor (rgPeriodLattice T.basis)
            (rgTorusEdgeWhiteEndpoint e) e.2 := by rw [← hw]
      _ = e.1.1 := quotientNeighbor_involutive (rgPeriodLattice T.basis)
        e.2 e.1.1
  · have hb := rgTorusPerfectMatchingIncidentEdge_blackEndpoint M (q, true) rfl
    simp [rgTorusPerfectMatchingOrientationAt, rgTorusEdgeWhiteEndpoint,
      quotientNeighbor, hb]

/-- The edge-orbit perfect matching as the repository's quotient matching
mate map, on the same full carrier. -/
@[expose] def rgTorusPerfectMatchingToHoneycomb {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    HoneycombTorusMatching (rgPeriodLattice T.basis) where
  mate v := quotientNeighbor (rgPeriodLattice T.basis) v
    (rgTorusPerfectMatchingOrientationAt M v)
  adjacent v := ⟨rgTorusPerfectMatchingOrientationAt M v, rfl⟩
  involutive := by
    intro v
    let e := rgTorusPerfectMatchingIncidentEdge M v
    have he := rgTorusPerfectMatchingIncidentEdge_mem M v
    let u := quotientNeighbor (rgPeriodLattice T.basis) v e.2
    have hu : u ∈ rgTorusEdgeOrbitSupport e := by
      simp only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton]
      rcases v with ⟨q, b⟩
      cases b
      · left
        simpa [u, e, rgTorusPerfectMatchingOrientationAt] using
          rgTorusPerfectMatchingIncidentEdge_neighbor M (q, false)
      · right
        simpa [u, e, rgTorusPerfectMatchingOrientationAt] using
          rgTorusPerfectMatchingIncidentEdge_neighbor M (q, true)
    have hsel := rgTorusPerfectMatchingIncidentEdge_mem M u
    have heq : rgTorusPerfectMatchingIncidentEdge M u = e :=
      rgTorusPerfectMatching_incident_edge_unique M hsel.1 he.1 hsel.2 hu
    change quotientNeighbor (rgPeriodLattice T.basis) u
      (rgTorusPerfectMatchingIncidentEdge M u).2 = v
    rw [heq]
    simpa [u] using quotientNeighbor_involutive (rgPeriodLattice T.basis) e.2 v

/-- Lift the finite quotient matching to the plane when each local neighbour
map is injective; the diagonal use has this property for sufficiently large
periods, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def rgTorusPerfectMatchingToPeriodic {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (hinj : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    PeriodicHoneycombMatching (rgPeriodLattice T.basis) :=
  (rgTorusPerfectMatchingToHoneycomb M).lift_of_injective hinj

/-- Rooted integer height observable of a quotient matching, using the
existing periodic lift and rooted normalization (Theorem 5.1 [`thm:coefficient-rg`]). -/
@[expose] def rgTorusPerfectMatchingRootedHeight {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (hinj : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    ℤ × ℤ → ℤ :=
  matchingHeight (rgTorusPerfectMatchingToPeriodic M hinj)

end

end TiltedIsing.Impl.RG

end
