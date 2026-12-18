-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.BlackVertex
public import TiltedIsing.External.Defs.Honeycomb
public import TiltedIsing.External.Defs.HoneycombForward
public import TiltedIsing.External.Defs.HoneycombNeighborCoord
public import TiltedIsing.External.Defs.HoneycombWhiteNeighborCoord
public import TiltedIsing.External.Defs.WhiteVertex

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TiltedIsing.Impl.Tetris.Basic

/-!
# The honeycomb graph for lozenge tilings

The vertices are the black and white unit triangles in the specified diagonal triangulation of
`ℤ²`; see §2 [`sec:tetris`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- The three white neighbors of a black vertex, indexed by plaquette orientation. -/
theorem honeycomb_adj_black_iff (p : HexCoord) (w : HexVertex) :
    honeycomb.Adj (blackVertex p) w ↔
      ∃ i : Fin 3, w = whiteVertex (honeycombNeighborCoord p i) := by
  constructor
  · intro h
    change honeycombForward (blackVertex p) w ∨ honeycombForward w (blackVertex p) at h
    rcases h with h | h
    · refine ⟨h.2.2.choose, ?_⟩
      apply Prod.ext
      · exact h.2.2.choose_spec
      · exact h.2.1
    · exact False.elim (by simpa [honeycombForward, blackVertex, whiteVertex] using h.2.1)
  · rintro ⟨i, rfl⟩
    change honeycombForward (blackVertex p) (whiteVertex _) ∨
      honeycombForward (whiteVertex _) (blackVertex p)
    left
    exact ⟨rfl, rfl, i, rfl⟩

/-- The three black neighbors of a white vertex, indexed by orientation. -/
theorem honeycomb_adj_white_iff (p : HexCoord) (v : HexVertex) :
    honeycomb.Adj (whiteVertex p) v ↔
      ∃ i : Fin 3, v = blackVertex (honeycombWhiteNeighborCoord p i) := by
  constructor
  · intro h
    change honeycombForward (whiteVertex p) v ∨ honeycombForward v (whiteVertex p) at h
    rcases h with h | h
    · have hv : false = true := by simpa [whiteVertex] using h.1
      cases hv
    · rcases h with ⟨hv, hp, ⟨i, hi⟩⟩
      rcases p with ⟨px, py⟩
      rcases v with ⟨⟨vx, vy⟩, vb⟩
      refine ⟨i, ?_⟩
      fin_cases i <;>
        simp_all [honeycombWhiteNeighborCoord, honeycombNeighborCoord,
          blackVertex, whiteVertex] <;> omega
  · rintro ⟨i, rfl⟩
    change honeycombForward (whiteVertex p) (blackVertex _) ∨
      honeycombForward (blackVertex _) (whiteVertex p)
    right
    refine ⟨rfl, rfl, i, ?_⟩
    fin_cases i <;> simp [honeycombWhiteNeighborCoord, honeycombNeighborCoord,
      blackVertex, whiteVertex]

/-- The neighbors of a black triangle are precisely its three white indexed neighbors. -/
theorem honeycomb_neighborSet_black (p : HexCoord) :
    honeycomb.neighborSet (blackVertex p) =
      Set.range (fun i : Fin 3 => whiteVertex (honeycombNeighborCoord p i)) := by
  ext w
  rw [SimpleGraph.mem_neighborSet, honeycomb_adj_black_iff]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩

/-- The neighbors of a white triangle are precisely its three black indexed neighbors. -/
theorem honeycomb_neighborSet_white (p : HexCoord) :
    honeycomb.neighborSet (whiteVertex p) =
      Set.range (fun i : Fin 3 => blackVertex (honeycombWhiteNeighborCoord p i)) := by
  ext v
  rw [SimpleGraph.mem_neighborSet, honeycomb_adj_white_iff]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩

instance honeycombLocallyFinite : honeycomb.LocallyFinite := by
  intro v
  cases hv : v.2 with
  | false =>
      have heq : v = whiteVertex v.1 := by
        ext <;> simp [whiteVertex, hv]
      rw [heq, honeycomb_neighborSet_white]
      infer_instance
  | true =>
      have heq : v = blackVertex v.1 := by
        ext <;> simp [blackVertex, hv]
      rw [heq, honeycomb_neighborSet_black]
      infer_instance

/-- The orientation of a honeycomb edge, read from its black endpoint. -/
def edgeOrientation (v w : HexVertex) : Fin 3 :=
  let p := if v.2 = true then v.1 else w.1
  let q := if v.2 = true then w.1 else v.1
  if q = honeycombNeighborCoord p 0 then 0
  else if q = honeycombNeighborCoord p 1 then 1
  else 2

/-- On a honeycomb edge, reversing its endpoints does not change its orientation. -/
theorem edgeOrientation_symm {v w : HexVertex} (h : honeycomb.Adj v w) :
    edgeOrientation v w = edgeOrientation w v := by
  change honeycombForward v w ∨ honeycombForward w v at h
  rcases h with h | h
  · rcases h with ⟨hv, hw, _⟩
    simp [edgeOrientation, hv, hw]
  · rcases h with ⟨hw, hv, _⟩
    simp [edgeOrientation, hv, hw]

/-- The orientation of the canonical black-to-white edge of index `i` is `i`. -/
theorem edgeOrientation_blackNeighbor (p : HexCoord) (i : Fin 3) :
    edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p i)) = i := by
  rcases p with ⟨px, py⟩
  fin_cases i <;>
    simp [edgeOrientation, honeycombNeighborCoord, blackVertex, whiteVertex,
      Prod.mk.injEq] <;> omega

/-- The indexed black neighbors of a white vertex have their indicated orientations. -/
theorem edgeOrientation_whiteNeighbor (p : HexCoord) (i : Fin 3) :
    edgeOrientation (whiteVertex p) (blackVertex (honeycombWhiteNeighborCoord p i)) = i := by
  have hadj := (honeycomb_adj_white_iff p _).2 ⟨i, rfl⟩
  rw [edgeOrientation_symm hadj]
  rcases p with ⟨px, py⟩
  fin_cases i <;>
    simp [edgeOrientation, honeycombWhiteNeighborCoord, honeycombNeighborCoord,
      blackVertex, whiteVertex, Prod.mk.injEq] <;> omega

/-- Each black vertex has exactly one neighbor of every orientation. -/
theorem black_has_unique_neighbor_of_orientation (p : HexCoord) (i : Fin 3) :
    ∃! w : HexVertex,
      honeycomb.Adj (blackVertex p) w ∧ edgeOrientation (blackVertex p) w = i := by
  rcases p with ⟨px, py⟩
  refine ⟨whiteVertex (honeycombNeighborCoord (px, py) i), ?_, ?_⟩
  · constructor
    · exact (honeycomb_adj_black_iff (px, py) _).2 ⟨i, rfl⟩
    · exact edgeOrientation_blackNeighbor (px, py) i
  · intro w hw
    rcases (honeycomb_adj_black_iff (px, py) w).1 hw.1 with ⟨j, rfl⟩
    rw [edgeOrientation_blackNeighbor] at hw
    rw [hw.2]

/-- Each white vertex has exactly one neighbor of every orientation. -/
theorem white_has_unique_neighbor_of_orientation (p : HexCoord) (i : Fin 3) :
    ∃! v : HexVertex,
      honeycomb.Adj (whiteVertex p) v ∧ edgeOrientation (whiteVertex p) v = i := by
  rcases p with ⟨px, py⟩
  refine ⟨blackVertex (honeycombWhiteNeighborCoord (px, py) i), ?_, ?_⟩
  · constructor
    · exact (honeycomb_adj_white_iff (px, py) _).2 ⟨i, rfl⟩
    · exact edgeOrientation_whiteNeighbor (px, py) i
  · intro v hv
    rcases (honeycomb_adj_white_iff (px, py) v).1 hv.1 with ⟨j, rfl⟩
    rw [edgeOrientation_whiteNeighbor] at hv
    rw [hv.2]

/-- The honeycomb graph is 3-regular. -/
theorem honeycomb_isThreeRegular : honeycomb.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.ncard_neighborSet]
  cases hv : v.2 with
  | false =>
      have heq : v = whiteVertex v.1 := by
        ext <;> simp [whiteVertex, hv]
      rw [heq, honeycomb_neighborSet_white]
      have hinj : Function.Injective
          (fun i : Fin 3 => blackVertex (honeycombWhiteNeighborCoord v.1 i)) := by
        intro i j hij
        have horient := congrArg (fun w => edgeOrientation (whiteVertex v.1) w) hij
        rw [edgeOrientation_whiteNeighbor, edgeOrientation_whiteNeighbor] at horient
        exact horient
      rw [Set.ncard_range_of_injective hinj]
      simp
  | true =>
      have heq : v = blackVertex v.1 := by
        ext <;> simp [blackVertex, hv]
      rw [heq, honeycomb_neighborSet_black]
      have hinj : Function.Injective
          (fun i : Fin 3 => whiteVertex (honeycombNeighborCoord v.1 i)) := by
        intro i j hij
        have horient := congrArg (fun w => edgeOrientation (blackVertex v.1) w) hij
        rw [edgeOrientation_blackNeighbor, edgeOrientation_blackNeighbor] at horient
        exact horient
      rw [Set.ncard_range_of_injective hinj]
      simp

/-- The honeycomb is bipartite, with the black and white triangles as its two parts. -/
theorem honeycomb_isBipartite : honeycomb.IsBipartite := by
  apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨{v | v.2 = true}, {v | v.2 = false}, ?_⟩
  constructor
  · rw [Set.disjoint_left]
    intro v hv hw
    cases v.2 <;> simp_all
  · intro v w h
    change honeycombForward v w ∨ honeycombForward w v at h
    rcases h with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.2.1, h.1⟩

end TiltedIsing.Impl.Lozenge

end
