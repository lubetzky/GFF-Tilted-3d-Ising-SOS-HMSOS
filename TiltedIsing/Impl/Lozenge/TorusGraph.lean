-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.TranslateHex

public import TiltedIsing.External.Defs.HoneycombTorusMatching
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HoneycombOffset
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientHoneycomb
public import TiltedIsing.External.Defs.QuotientNeighbor

public import TiltedIsing.Impl.Lozenge.TorusLattice
public import TiltedIsing.Impl.Lozenge.PatternCount

/-!
# The quotient of the existing honeycomb

Triangle coordinates are quotiented by translations, leaving their colour
unchanged. The periods are ΥΓ from §3.1.3 [`sec:periodic-hmsos`]; no new planar graph is used.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Compatibility lemma. -/
theorem quotientNeighbor_mk (L : AddSubgroup HexCoord) (v : HexVertex) (i : Fin 3) :
    quotientNeighbor L (quotientHex L v) i = quotientHex L (lozengeNeighbor v i) := by
  rcases v with ⟨⟨x, y⟩, b⟩
  cases b <;> fin_cases i <;>
    simp [quotientNeighbor, quotientHex, lozengeNeighbor, honeycombOffset,
      honeycombNeighborCoord, honeycombWhiteNeighborCoord, blackVertex, whiteVertex,
      ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_neg, sub_eq_add_neg]

/-- Compatibility lemma. -/
theorem quotientNeighbor_involutive (L : AddSubgroup HexCoord) (i : Fin 3) :
    Function.Involutive (fun v => quotientNeighbor L v i) := by
  rintro ⟨p, b⟩
  cases b <;> simp [quotientNeighbor]

/-- Compatibility lemma. -/
theorem quotientHex_eq_iff (L : AddSubgroup HexCoord) (v w : HexVertex) :
    quotientHex L v = quotientHex L w ↔ v.1 - w.1 ∈ L ∧ v.2 = w.2 := by
  simp only [quotientHex, Prod.mk.injEq, QuotientAddGroup.eq_iff_sub_mem]

/-- Every quotient triangle has a representative in the plane honeycomb. -/
theorem quotientHex_surjective (L : AddSubgroup HexCoord) :
    Function.Surjective (quotientHex L) := by
  rintro ⟨q, b⟩
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨(p, b), rfl⟩

/-- The diagonal honeycomb torus graph of the physical periods, §3.1.3 [`sec:periodic-hmsos`]. -/
abbrev honeycombTorus (n Θ₁ Θ₂ : ℕ+) := quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)

/-- The quotient graph is exactly the image of the plane graph. -/
theorem quotientHoneycomb_adj_iff (L : AddSubgroup HexCoord)
    (v w : QuotientHexVertex L) :
    (quotientHoneycomb L).Adj v w ↔
      ∃ a b : HexVertex, quotientHex L a = v ∧ quotientHex L b = w ∧ honeycomb.Adj a b := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨a, rfl⟩ := quotientHex_surjective L v
    refine ⟨a, lozengeNeighbor a i, rfl, (quotientNeighbor_mk L a i).symm, ?_⟩
    rcases a with ⟨p, b⟩
    cases b
    · exact (honeycomb_adj_white_iff p _).mpr ⟨i, rfl⟩
    · exact (honeycomb_adj_black_iff p _).mpr ⟨i, rfl⟩
  · rintro ⟨a, b, rfl, rfl, hab⟩
    refine ⟨edgeOrientation a b, ?_⟩
    rw [quotientNeighbor_mk, lozengeNeighbor_eq_of_adj a b hab]

/-- The neighbours of a quotient triangle form the range of its three indexed neighbours. -/
theorem quotientHoneycomb_neighborSet (L : AddSubgroup HexCoord)
    (v : QuotientHexVertex L) :
    (quotientHoneycomb L).neighborSet v = Set.range (quotientNeighbor L v) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, quotientHoneycomb, Set.mem_range]
  exact exists_congr (fun _ => eq_comm)

noncomputable instance quotientHoneycombLocallyFinite (L : AddSubgroup HexCoord) :
    (quotientHoneycomb L).LocallyFinite := by
  intro v
  rw [quotientHoneycomb_neighborSet]
  exact (Set.finite_range _).fintype

/-- Quotienting cannot increase the honeycomb degree. -/
theorem quotientHoneycomb_degree_le (L : AddSubgroup HexCoord)
    (v : QuotientHexVertex L) : (quotientHoneycomb L).degree v ≤ 3 := by
  rw [← SimpleGraph.ncard_neighborSet, quotientHoneycomb_neighborSet]
  calc
    (Set.range (quotientNeighbor L v)).ncard =
        (quotientNeighbor L v '' (Set.univ : Set (Fin 3))).ncard := by simp
    _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_image_le
    _ = 3 := by simp

/-- The subgraph of a torus matching on the same quotient graph. -/
def HoneycombTorusMatching.subgraph {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) : (quotientHoneycomb L).Subgraph where
  verts := Set.univ
  Adj v w := M.mate v = w
  adj_sub := by intro v w h; rw [← h]; exact M.adjacent v
  edge_vert := by simp
  symm := ⟨by
    intro v w h
    rw [← h, M.involutive]⟩

/-- The mate encoding gives a perfect matching in Mathlib's graph sense. -/
theorem HoneycombTorusMatching.isPerfectMatching {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) : M.subgraph.IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  change ∃! w, M.mate v = w
  exact ⟨M.mate v, rfl, fun w hw => hw.symm⟩

end TiltedIsing.Impl.Lozenge

end
