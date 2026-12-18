-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import TiltedIsing.Impl.Lozenge.GeometrySupport

import Mathlib.Tactic

/-!
# Connected animals for the support grid

The parallelogram cells in §3.1.2 [`sec:fattening`] use corner adjacency. This file records
that lattice animal carrier on the already proved `HexCoord = ℤ × ℤ` grid and proves
the usual bounded-degree rooted animal count used by the support encoding.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph TiltedIsing.Impl.Combinatorics

/-- The three possible coordinate differences in one coordinate of a corner step,
§3.1.2 [`sec:fattening`]. -/
def supportCornerCoordinateOffsets : Finset ℤ := {-1, 0, 1}

/-- The eight nonzero corner offsets of the parallelogram grid, §3.1.2 [`sec:fattening`]. -/
def supportCornerOffsets : Finset HexCoord :=
  (supportCornerCoordinateOffsets.product supportCornerCoordinateOffsets).erase (0, 0)

/-- Cells are adjacent when they share a side or a corner, §3.1.2 [`sec:fattening`]. -/
def supportCornerNeighbors (p : HexCoord) : Finset HexCoord :=
  supportCornerOffsets.image (fun d => p + d)

/-- The corner-adjacency graph for the source's parallelogram grid. -/
def SupportCornerAdj (p q : HexCoord) : Prop :=
  p ≠ q ∧ max (Int.natAbs (p.1 - q.1)) (Int.natAbs (p.2 - q.2)) = 1

/-- The corner-adjacency graph for the source's parallelogram grid. -/
def supportCornerGraph : SimpleGraph HexCoord where
  Adj := SupportCornerAdj
  symm := ⟨by
    intro p q h
    rcases h with ⟨hne, hdist⟩
    refine ⟨hne.symm, ?_⟩
    have h₁ : Int.natAbs (q.1 - p.1) = Int.natAbs (p.1 - q.1) := by
      rw [show q.1 - p.1 = -(p.1 - q.1) by omega, Int.natAbs_neg]
    have h₂ : Int.natAbs (q.2 - p.2) = Int.natAbs (p.2 - q.2) := by
      rw [show q.2 - p.2 = -(p.2 - q.2) by omega, Int.natAbs_neg]
    rw [h₁, h₂]
    exact hdist
  ⟩
  loopless := ⟨by
    intro p h
    exact h.1 rfl
  ⟩

private theorem int_ediv_step_left (n x y : ℤ) (hn : 0 < n) (hxy : x - y = 1) :
    x / n = y / n ∨ x / n = y / n + 1 := by
  let a := x / n
  let b := y / n
  have hx := (Int.ediv_eq_iff_of_pos hn).mp (show x / n = a from rfl)
  have hy := (Int.ediv_eq_iff_of_pos hn).mp (show y / n = b from rfl)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxyR : (x : ℝ) - y = 1 := by exact_mod_cast hxy
  have hxaI : n * a ≤ x := by nlinarith [hx.1]
  have hxbI : x < n * (a + 1) := by nlinarith [hx.2]
  have hybI : n * b ≤ y := by nlinarith [hy.1]
  have hycI : y < n * (b + 1) := by nlinarith [hy.2]
  have hxa : n * (a : ℝ) ≤ x := by exact_mod_cast hxaI
  have hxb : (x : ℝ) < n * ((a : ℝ) + 1) := by exact_mod_cast hxbI
  have hyb : n * (b : ℝ) ≤ y := by exact_mod_cast hybI
  have hyc : (y : ℝ) < n * ((b : ℝ) + 1) := by exact_mod_cast hycI
  have hnot₁ : ¬ b + 2 ≤ a := by
    intro hbad
    have hp : n * ((b : ℝ) + 2) ≤ n * (a : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) (by positivity)
    nlinarith
  have hnot₂ : ¬ a + 1 ≤ b := by
    intro hbad
    have hp : n * ((a : ℝ) + 1) ≤ n * (b : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) (by positivity)
    nlinarith
  change a = b ∨ a = b + 1
  omega

private theorem int_ediv_near (n x y : ℤ) (hn : 0 < n)
    (hxy : (x - y).natAbs ≤ 1) : ((x / n) - (y / n)).natAbs ≤ 1 := by
  have hxy' : (x - y).natAbs ≤ (1 : ℤ).natAbs := by simpa using hxy
  have hsquare := (Int.natAbs_le_iff_sq_le).mp hxy'
  have hbounds : -1 ≤ x - y ∧ x - y ≤ 1 := by constructor <;> nlinarith
  by_cases hzero : x - y = 0
  · have heq : x = y := by omega
    simp [heq]
  · have hcases : x - y = 1 ∨ y - x = 1 := by omega
    rcases hcases with hpos | hneg
    · rcases int_ediv_step_left n x y hn hpos with h | h
      · simp [h]
      · have hdiff : x / n - y / n = 1 := by omega
        simp [hdiff]
    · rcases int_ediv_step_left n y x hn hneg with h | h
      · simp [h]
      · have hdiff : x / n - y / n = -1 := by omega
        simp [hdiff]

/-- Quotienting nearby lattice anchors by an integral grid side preserves corner
adjacency, §3.1.2 [`sec:fattening`]. -/
theorem supportCorner_eq_or_adj_of_nearbyAnchors (n : ℕ+)
    (p q : HexCoord)
    (h₁ : (p.1 - q.1).natAbs ≤ 1) (h₂ : (p.2 - q.2).natAbs ≤ 1) :
    (p.1 / (n : ℤ), p.2 / (n : ℤ)) = (q.1 / (n : ℤ), q.2 / (n : ℤ)) ∨
      SupportCornerAdj (p.1 / (n : ℤ), p.2 / (n : ℤ))
        (q.1 / (n : ℤ), q.2 / (n : ℤ)) := by
  have hn : (0 : ℤ) < n := by exact_mod_cast n.pos
  have h₁' := int_ediv_near (n : ℤ) p.1 q.1 hn h₁
  have h₂' := int_ediv_near (n : ℤ) p.2 q.2 hn h₂
  by_cases heq : (p.1 / (n : ℤ), p.2 / (n : ℤ)) =
      (q.1 / (n : ℤ), q.2 / (n : ℤ))
  · exact Or.inl heq
  · right
    refine ⟨heq, ?_⟩
    dsimp
    have hmaxle : max ((p.1 / (n : ℤ) - q.1 / (n : ℤ)).natAbs)
        ((p.2 / (n : ℤ) - q.2 / (n : ℤ)).natAbs) ≤ 1 := max_le h₁' h₂'
    have hmaxne : max ((p.1 / (n : ℤ) - q.1 / (n : ℤ)).natAbs)
        ((p.2 / (n : ℤ) - q.2 / (n : ℤ)).natAbs) ≠ 0 := by
      intro hzero
      have hz₁ : (p.1 / (n : ℤ) - q.1 / (n : ℤ)).natAbs = 0 := by omega
      have hz₂ : (p.2 / (n : ℤ) - q.2 / (n : ℤ)).natAbs = 0 := by omega
      have hp₁ : p.1 / (n : ℤ) = q.1 / (n : ℤ) := by
        have := Int.natAbs_eq_zero.mp hz₁
        omega
      have hp₂ : p.2 / (n : ℤ) = q.2 / (n : ℤ) := by
        have := Int.natAbs_eq_zero.mp hz₂
        omega
      exact heq (Prod.ext hp₁ hp₂)
    omega

private theorem honeycomb_adj_anchor_nearby {v w : HexVertex} (h : honeycomb.Adj v w) :
    (v.1.1 - w.1.1).natAbs ≤ 1 ∧ (v.1.2 - w.1.2).natAbs ≤ 1 := by
  rcases v with ⟨⟨x, y⟩, b⟩
  rcases w with ⟨⟨x', y'⟩, c⟩
  cases b
  · rcases (honeycomb_adj_white_iff (x, y) ((x', y'), c)).mp h with ⟨i, hi⟩
    have hcoord : (x', y') = honeycombWhiteNeighborCoord (x, y) i := by
      have hh := congrArg Prod.fst hi
      simpa [whiteVertex, blackVertex] using hh
    fin_cases i <;> simp [honeycombWhiteNeighborCoord] at hcoord <;>
      rcases hcoord with ⟨rfl, rfl⟩ <;> simp
  · rcases (honeycomb_adj_black_iff (x, y) ((x', y'), c)).mp h with ⟨i, hi⟩
    have hcoord : (x', y') = honeycombNeighborCoord (x, y) i := by
      have hh := congrArg Prod.fst hi
      simpa [whiteVertex, blackVertex] using hh
    fin_cases i <;> simp [honeycombNeighborCoord] at hcoord <;>
      rcases hcoord with ⟨rfl, rfl⟩ <;> simp

/-- Honeycomb adjacency induces equal or corner-adjacent support cells, §3.1.2 [`sec:fattening`]. -/
theorem supportCell_eq_or_adj_of_honeycombAdj (n : ℕ+) {v w : HexVertex}
    (h : honeycomb.Adj v w) :
    supportCell n v = supportCell n w ∨
      SupportCornerAdj (supportCell n v) (supportCell n w) := by
  have hnear := honeycomb_adj_anchor_nearby h
  exact supportCorner_eq_or_adj_of_nearbyAnchors n v.1 w.1 hnear.1 hnear.2

/-- The cell of a supported triangle is a vertex of the finite cell support. -/
private def supportCellVertex (n : ℕ+) (V : Finset HexVertex)
    (v : ↥(V : Set HexVertex)) : ↥((supportCells n V : Finset HexCoord) : Set HexCoord) :=
  ⟨supportCell n v.1, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩

/-- A honeycomb path inside a finite triangle support projects to a path of cells under
corner adjacency. Steps within a single cell collapse using reflexivity, §3.1.2 [`sec:fattening`]. -/
private theorem supportCellVertex_reachable (n : ℕ+) (V : Finset HexVertex)
    {v w : ↥(V : Set HexVertex)}
    (h : (honeycomb.induce (V : Set HexVertex)).Reachable v w) :
    (supportCornerGraph.induce (supportCells n V : Set HexCoord)).Reachable
      (supportCellVertex n V v) (supportCellVertex n V w) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hstep ih =>
      have hstep' : honeycomb.Adj a.1 b.1 := hstep
      rcases supportCell_eq_or_adj_of_honeycombAdj n hstep' with heq | hadj
      · have heq' : supportCellVertex n V a = supportCellVertex n V b := Subtype.ext heq
        rw [← heq']
        exact ih
      · exact Relation.ReflTransGen.tail ih hadj

/-- Connected triangle supports have connected occupied cells in the corner graph,
§3.1.2 [`sec:fattening`]. -/
theorem supportCells_connected_of_triangleSupportConnected (n : ℕ+)
    (V : Finset HexVertex) (hV : (honeycomb.induce (V : Set HexVertex)).Connected) :
    (supportCornerGraph.induce (supportCells n V : Set HexCoord)).Connected := by
  classical
  obtain ⟨root⟩ := hV.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨supportCellVertex n V root, ?_⟩
  intro p
  obtain ⟨w, hw, hwp⟩ := Finset.mem_image.mp p.2
  have hpath := supportCellVertex_reachable n V
    (hV.preconnected root ⟨w, hw⟩)
  have hcell : supportCellVertex n V ⟨w, hw⟩ = p := Subtype.ext hwp
  simpa only [hcell] using hpath

private theorem int_mem_supportCornerCoordinateOffsets {z : ℤ} (hz : z.natAbs ≤ 1) :
    z ∈ supportCornerCoordinateOffsets := by
  have hz' : z.natAbs ≤ (1 : ℤ).natAbs := by simpa using hz
  have hsquare : z ^ 2 ≤ 1 := by
    have h := (Int.natAbs_le_iff_sq_le).mp hz'
    simpa using h
  have hlo : -1 ≤ z := by nlinarith
  have hhi : z ≤ 1 := by nlinarith
  simp [supportCornerCoordinateOffsets]
  omega

private theorem supportCornerGraph_neighbor_mem (p q : HexCoord)
    (h : supportCornerGraph.Adj p q) : q ∈ supportCornerNeighbors p := by
  change SupportCornerAdj p q at h
  rcases h with ⟨hne, hdist⟩
  have h₁ : (p.1 - q.1).natAbs ≤ 1 := by
    calc
      _ ≤ max (p.1 - q.1).natAbs (p.2 - q.2).natAbs := le_max_left _ _
      _ = 1 := hdist
  have h₂ : (p.2 - q.2).natAbs ≤ 1 := by
    calc
      _ ≤ max (p.1 - q.1).natAbs (p.2 - q.2).natAbs := le_max_right _ _
      _ = 1 := hdist
  have h₁' : q.1 - p.1 ∈ supportCornerCoordinateOffsets := by
    apply int_mem_supportCornerCoordinateOffsets
    rw [show q.1 - p.1 = -(p.1 - q.1) by omega, Int.natAbs_neg]
    exact h₁
  have h₂' : q.2 - p.2 ∈ supportCornerCoordinateOffsets := by
    apply int_mem_supportCornerCoordinateOffsets
    rw [show q.2 - p.2 = -(p.2 - q.2) by omega, Int.natAbs_neg]
    exact h₂
  have hne' : (q.1 - p.1, q.2 - p.2) ≠ (0, 0) := by
    intro hz
    apply hne
    have hz₁ := congrArg Prod.fst hz
    have hz₂ := congrArg Prod.snd hz
    have hpq₁ : p.1 = q.1 := by dsimp at hz₁; omega
    have hpq₂ : p.2 = q.2 := by dsimp at hz₂; omega
    exact Prod.ext hpq₁ hpq₂
  apply Finset.mem_image.mpr
  refine ⟨(q.1 - p.1, q.2 - p.2), ?_, ?_⟩
  · exact Finset.mem_erase.mpr ⟨hne', Finset.mem_product.mpr ⟨h₁', h₂'⟩⟩
  · apply Prod.ext <;> dsimp [supportCornerNeighbors] <;> omega

/-- Each grid cell has at most eight corner neighbors, §3.1.2 [`sec:fattening`]. -/
theorem supportCornerGraph_neighbors_bound (p : HexCoord) :
    (supportCornerGraph.neighborSet p).Finite ∧
      (supportCornerGraph.neighborSet p).ncard ≤ 8 := by
  classical
  have hsub : supportCornerGraph.neighborSet p ⊆ supportCornerNeighbors p := by
    intro q hq
    exact supportCornerGraph_neighbor_mem p q (by simpa using hq)
  have hcard := Set.ncard_le_ncard hsub (supportCornerNeighbors p).finite_toSet
  refine ⟨(supportCornerNeighbors p).finite_toSet.subset hsub, ?_⟩
  calc
    (supportCornerGraph.neighborSet p).ncard ≤ (supportCornerNeighbors p : Set HexCoord).ncard := hcard
    _ = (supportCornerNeighbors p).card := by simp
    _ ≤ supportCornerOffsets.card := by
      change (supportCornerOffsets.image (fun d => p + d)).card ≤ supportCornerOffsets.card
      exact Finset.card_image_le
    _ = 8 := by norm_num [supportCornerOffsets, supportCornerCoordinateOffsets]

noncomputable instance supportCornerGraphLocallyFinite :
    supportCornerGraph.LocallyFinite := by
  classical
  intro p
  let hfinite : (supportCornerGraph.neighborSet p).Finite :=
    (supportCornerGraph_neighbors_bound p).1
  letI : Finite (↥(supportCornerGraph.neighborSet p)) := hfinite.to_subtype
  exact Fintype.ofFinite _

noncomputable instance supportCornerGraphDecidable :
    DecidableRel supportCornerGraph.Adj := Classical.decRel _

private theorem supportCornerGraph_degree_le_eight (p : HexCoord) :
    supportCornerGraph.degree p ≤ 8 := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact (supportCornerGraph_neighbors_bound p).2

/-- The number of corner-connected sets of `m` cells containing a specified root is
at most `8^(2(m-1))`, by the depth-first walk count. This is the animal bound used
in §3.1.2 [`sec:fattening`]. -/
theorem supportCornerAnimalCount (root : HexCoord) (m : ℕ) :
    (connectedVertexSetsMeetingRoots supportCornerGraph {root} m).ncard ≤
      8 ^ (2 * (m - 1)) := by
  have h := connectedSetCountOnRoots supportCornerGraph 8
    supportCornerGraph_degree_le_eight {root} m
  simpa using h

/-- Rooted corner-connected cell shapes of size at most `M`. Rooting at the origin
chooses one representative of each shape up to grid translation, §3.1.2 [`sec:fattening`]. -/
noncomputable def supportCornerAnimalsRootedUpTo (M : ℕ) : Finset (Finset HexCoord) := by
  classical
  letI := supportCornerGraphLocallyFinite
  letI := supportCornerGraphDecidable
  exact (Finset.range (M + 1)).biUnion fun m =>
    (connectedVertexSetsMeetingRoots_finite supportCornerGraph {(0, 0)} m).toFinset

/-- A rooted lattice animal with at most `M` cells has at most `128^M` possible
shapes. This is the exponential animal estimate used in §3.1.2 [`sec:fattening`]. -/
theorem supportCornerAnimalsRootedUpTo_card_le (M : ℕ) (hM : 1 ≤ M) :
    (supportCornerAnimalsRootedUpTo M).card ≤ 128 ^ M := by
  classical
  letI := supportCornerGraphLocallyFinite
  letI := supportCornerGraphDecidable
  have hfinite (m : ℕ) :
      (connectedVertexSetsMeetingRoots supportCornerGraph {(0, 0)} m).Finite :=
    connectedVertexSetsMeetingRoots_finite supportCornerGraph {(0, 0)} m
  have hcard : (supportCornerAnimalsRootedUpTo M).card ≤
      ∑ m ∈ Finset.range (M + 1),
        (connectedVertexSetsMeetingRoots supportCornerGraph {(0, 0)} m).ncard := by
    rw [supportCornerAnimalsRootedUpTo]
    calc
      _ ≤ ∑ m ∈ Finset.range (M + 1),
          ((hfinite m).toFinset).card :=
        Finset.card_biUnion_le
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (Set.ncard_eq_toFinset_card _ (hfinite m)).symm
  have hsum :
      (∑ m ∈ Finset.range (M + 1),
        (connectedVertexSetsMeetingRoots supportCornerGraph {(0, 0)} m).ncard) ≤
        (M + 1) * 64 ^ M := by
    calc
      _ ≤ ∑ m ∈ Finset.range (M + 1), 64 ^ M := by
        apply Finset.sum_le_sum
        intro m hm
        have hmM : m ≤ M := by simpa using (Finset.mem_range.mp hm)
        have ha := supportCornerAnimalCount (0, 0) m
        have hp : 8 ^ (2 * (m - 1)) ≤ 64 ^ M := by
          calc
            _ = 64 ^ (m - 1) := by
              rw [show 64 = 8 ^ 2 by norm_num, ← pow_mul]
            _ ≤ 64 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
        exact ha.trans hp
      _ = _ := by simp
  have hplus : ∀ M : ℕ, 1 ≤ M → M + 1 ≤ 2 ^ M := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ n ih =>
      intro hk
      by_cases hn : n = 0
      · subst n
        norm_num
      · have hp := ih (by omega)
        calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hp
          _ = 2 ^ (n + 1) := by simp [pow_succ, Nat.mul_comm]
  have hMpow := hplus M hM
  calc
    (supportCornerAnimalsRootedUpTo M).card ≤ (M + 1) * 64 ^ M := hcard.trans hsum
    _ ≤ 2 ^ M * 64 ^ M := Nat.mul_le_mul_right _ hMpow
    _ = 128 ^ M := by rw [← Nat.mul_pow]

end TiltedIsing.Impl.Lozenge
