-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Honeycomb
public import TiltedIsing.Impl.Dimers.PatternAlgebraBasic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Finite honeycomb regions and their bipartite enumeration

The region carrier for the finite planar clause of Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]. No matching or phase condition is part of the region definition.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- The graph of triangles omitted from a finite honeycomb region. In particular this is
the induced graph on the complement, rather than the graph-theoretic complement. -/
def honeycombExterior (R : Finset HexVertex) : SimpleGraph {v : HexVertex // v ∉ R} :=
  honeycomb.induce {v | v ∉ R}

/-- A finite set of honeycomb triangles has no holes if every connected component of its
omitted-triangle graph is infinite.

This is a SUFFICIENT condition for the hexagonal-inner-face hypothesis of Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]: with no finite omitted components, every bounded face of the induced graph
is an elementary hexagon. It is NOT equivalent to that hypothesis: for the three neighbours
of a vertex, or the induced 10-vertex path on the 12-cycle around three hexagons sharing a
vertex, the induced graph has no bounded face but the omitted centre is a finite component.
Omitted vertices can
touch the region only at points, so a finite omitted component need not create a bounded
face. This explanation is not a formal planar-embedding theorem. -/
def HoneycombHoleFree (R : Finset HexVertex) : Prop :=
  ∀ C : (honeycombExterior R).ConnectedComponent, C.supp.Infinite

/-- A finite planar region with hexagonal inner faces, represented by its triangles
(Lemma 4.2 [`lem:pattern-algebra`]). Finiteness is in `vertices`; the only geometric restriction is the
absence of finite components of the omitted-triangle graph. -/
structure FinitePlanarHoneycombRegion where
  vertices : Finset HexVertex
  noHoles : HoneycombHoleFree vertices

/-- Fixed black and white enumerations of a region. Equal cardinality is required only
by this indexing object, not by the region or its no-holes property. -/
structure HoneycombRegionEnumeration (R : Finset HexVertex) (n : ℕ) where
  black : Fin n ≃ {v : HexVertex // v ∈ R ∧ v.2 = true}
  white : Fin n ≃ {v : HexVertex // v ∈ R ∧ v.2 = false}

/-- The finite bipartite graph of an enumerated region is the induced honeycomb graph:
an edge is present exactly when its enumerated black and white triangles are adjacent. -/
noncomputable def HoneycombRegionEnumeration.graph {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) : FiniteBipartiteGraph n := by
  classical
  exact ⟨Finset.univ.filter fun e => honeycomb.Adj (E.black e.1).1 (E.white e.2).1⟩

/-- The graph construction retains all and only the honeycomb edges of the region. -/
@[simp] theorem HoneycombRegionEnumeration.mem_graph_edges {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (b w : Fin n) :
    (b, w) ∈ E.graph.edges ↔ honeycomb.Adj (E.black b).1 (E.white w).1 := by
  classical
  simp [HoneycombRegionEnumeration.graph]

/-- A complement component of a hole-free region escapes every finite set of triangles.
This supplies the unboundedness step when a discrete cycle separation theorem is available. -/
theorem HoneycombHoleFree.exists_reachable_outside {R : Finset HexVertex}
    (hR : HoneycombHoleFree R) (v : {v : HexVertex // v ∉ R}) (S : Finset HexVertex) :
    ∃ w : {v : HexVertex // v ∉ R},
      (honeycombExterior R).Reachable v w ∧ w.1 ∉ S := by
  have hinf := (hR ((honeycombExterior R).connectedComponentMk v)).image
    Subtype.val_injective.injOn
  obtain ⟨w, hw, hwS⟩ := hinf.exists_notMem_finset S
  obtain ⟨u, hu, rfl⟩ := hw
  refine ⟨u, ?_, hwS⟩
  exact SimpleGraph.ConnectedComponent.eq.mp hu.symm

/-- A finite adjacency-closed set of omitted triangles must be empty in a hole-free region.
This is a discrete filling consequence of the region definition, independent of matchings. -/
theorem HoneycombHoleFree.eq_empty_of_closed {R S : Finset HexVertex}
    (hR : HoneycombHoleFree R) (hSR : ∀ v ∈ S, v ∉ R)
    (hclosed : ∀ v ∈ S, ∀ w, w ∉ R → honeycomb.Adj v w → w ∈ S) : S = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨w, hw, hwS⟩ := hR.exists_reachable_outside ⟨v, hSR v hv⟩ S
  apply hwS
  obtain ⟨p⟩ := hw
  have hprop : ∀ {a b : {v : HexVertex // v ∉ R}},
      (honeycombExterior R).Walk a b → a.1 ∈ S → b.1 ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
        intro ha
        exact ih (hclosed a.1 ha b.1 b.2 hab)
  exact hprop p hv

/-- A purely finite characterization of no holes: every nonempty finite set of omitted
triangles has an edge to an omitted triangle outside that set. -/
theorem honeycombHoleFree_iff_boundary (R : Finset HexVertex) :
    HoneycombHoleFree R ↔
      ∀ S : Finset HexVertex, S.Nonempty → (∀ v ∈ S, v ∉ R) →
        ∃ v ∈ S, ∃ w, w ∉ R ∧ honeycomb.Adj v w ∧ w ∉ S := by
  classical
  constructor
  · intro hR S hS hSR
    by_contra h
    have hclosed : ∀ v ∈ S, ∀ w, w ∉ R → honeycomb.Adj v w → w ∈ S := by
      intro v hv w hwR hadj
      by_contra hwS
      exact h ⟨v, hv, w, hwR, hadj, hwS⟩
    exact hS.ne_empty (hR.eq_empty_of_closed hSR hclosed)
  · intro h C hfin
    let S : Finset HexVertex := hfin.toFinset.image Subtype.val
    have hS : S.Nonempty := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      exact ⟨v.1, Finset.mem_image.mpr ⟨v, hfin.mem_toFinset.mpr hv, rfl⟩⟩
    have hSR : ∀ v ∈ S, v ∉ R := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact u.2
    obtain ⟨v, hv, w, hwR, hadj, hwS⟩ := h S hS hSR
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hwC : (⟨w, hwR⟩ : {v : HexVertex // v ∉ R}) ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp (hfin.mem_toFinset.mp hu) hadj
    exact hwS (Finset.mem_image.mpr ⟨⟨w, hwR⟩, hfin.mem_toFinset.mpr hwC, rfl⟩)

/-- A finite set whose inner vertex boundary lies in a hole-free region is contained in
the region. For a prospective Jordan interior, this reduces filling to proving that every
edge leaving the interior starts on the cycle. No planar separation is assumed here. -/
theorem HoneycombHoleFree.fill_finite {R I : Finset HexVertex}
    (hR : HoneycombHoleFree R)
    (hboundary : ∀ v ∈ I, ∀ w, honeycomb.Adj v w → w ∉ I → v ∈ R) : I ⊆ R := by
  classical
  have hempty : I \ R = ∅ := hR.eq_empty_of_closed
    (fun _ hv => (Finset.mem_sdiff.mp hv).2) (by
      intro v hv w hwR hadj
      refine Finset.mem_sdiff.mpr ⟨?_, hwR⟩
      by_contra hwI
      exact (Finset.mem_sdiff.mp hv).2
        (hboundary v (Finset.mem_sdiff.mp hv).1 w hadj hwI))
  intro v hv
  by_contra hvR
  have : v ∈ I \ R := Finset.mem_sdiff.mpr ⟨hv, hvR⟩
  simp [hempty] at this

/-- The empty region satisfies the no-holes definition. More generally, a honeycomb
vertex always has a neighbor with strictly larger sum of lattice coordinates, so a
nonempty finite set cannot be closed under all honeycomb neighbors. -/
theorem honeycombHoleFree_empty : HoneycombHoleFree ∅ := by
  classical
  apply (honeycombHoleFree_iff_boundary ∅).mpr
  intro S hS _
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun v => v.1.1 + v.1.2) hS
  cases hc : v.2 with
  | false =>
      let w := blackVertex (v.1 + (0, 1))
      refine ⟨v, hv, w, by simp, ?_, ?_⟩
      · have heq : v = whiteVertex v.1 := Prod.ext rfl hc
        rw [heq, honeycomb_adj_white_iff]
        exact ⟨0, rfl⟩
      · intro hw
        have hh := hmax w hw
        simp [w, blackVertex] at hh
  | true =>
      let w := whiteVertex (v.1 + (1, 0))
      refine ⟨v, hv, w, by simp, ?_, ?_⟩
      · have heq : v = blackVertex v.1 := Prod.ext rfl hc
        rw [heq, honeycomb_adj_black_iff]
        exact ⟨1, rfl⟩
      · intro hw
        have hh := hmax w hw
        simp [w, whiteVertex] at hh

/-
Statement — region definition (Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`])

Lean statements, verbatim:

def HoneycombHoleFree (R : Finset HexVertex) : Prop :=
  ∀ C : (honeycombExterior R).ConnectedComponent, C.supp.Infinite

structure FinitePlanarHoneycombRegion where
  vertices : Finset HexVertex
  noHoles : HoneycombHoleFree vertices

* Finite region: `vertices : Finset HexVertex`.
* Triangles as vertices: `HexVertex` from `Lozenge.Honeycomb`.
* No finite complement component: the universal quantifier over components of
  `honeycombExterior vertices` and `C.supp.Infinite`.
* Complement uses honeycomb connectivity: `honeycombExterior` is the induced
  honeycomb on omitted triangles.
* Hexagonal-inner-face interpretation: explained in `HoneycombHoleFree`'s docstring;
  no formal planar-embedding equivalence is claimed.
* No tileability, sign, or phase assumption is included in either definition.

The constant-sign theorem and the source normalized corollary are NOT established by
this module. `fill_finite` provides the filling step only after a finite interior with
the stated boundary property has been constructed.
-/

end TiltedIsing.Impl.Dimers

end
