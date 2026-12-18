-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.Footprint

/-!
# Complete stacks of a planar reference footprint

The radius-two neighborhood and its two positive coordinate edges implement
§3.1.2 [`sec:fattening`]. Coordinates are the relabeled sorting
coordinates of `hmsosFootprint`, so the sorting direction is coordinate `2`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

noncomputable section

/-- The finite set `D‡` of §3.1.2 [`sec:fattening`], in the sorting plane. -/
def footprintStackNeighborhood (D : Finset Square) : Finset Square :=
  D.biUnion footprintSquareBlock

theorem footprintStackNeighborhood_coe (D : Finset Square) :
    (footprintStackNeighborhood D : Set Square) = nbhd2 (D : Set Square) := by
  have hball (x y : Square) :
      y ∈ footprintSquareBlock x ↔ sqStarDist y x ≤ 2 := by
    simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def,
      sqStarDist_eq_supDist, max_le_iff]
    omega
  ext y
  simp only [footprintStackNeighborhood, Finset.mem_coe, Finset.mem_biUnion, hball]
  change (∃ x ∈ D, sqStarDist y x ≤ 2) ↔
    sInf ((fun x => (sqStarDist y x : WithTop ℕ)) '' (D : Set Square)) ≤ 2
  constructor
  · rintro ⟨x, hx, hdist⟩
    exact (sInf_le (Set.mem_image_of_mem _ hx)).trans (by exact_mod_cast hdist)
  · intro hdist
    by_cases hD : D.Nonempty
    · have hnonempty : ((fun x => (sqStarDist y x : WithTop ℕ)) ''
          (D : Set Square)).Nonempty := hD.to_set.image _
      obtain ⟨x, hx, heq⟩ := csInf_mem hnonempty
      refine ⟨x, hx, ?_⟩
      rw [← heq] at hdist
      exact WithTop.coe_le_coe.mp hdist
    · have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      simp [hempty] at hdist

theorem footprintStackNeighborhood_card_le (D : Finset Square) :
    (footprintStackNeighborhood D).card ≤ 25 * D.card := by
  calc
    _ ≤ ∑ x ∈ D, (footprintSquareBlock x).card := Finset.card_biUnion_le
    _ = _ := by simp [footprintSquareBlock_card, Nat.mul_comm]

/-- Positive sorting-plane neighbor; these label undirected coordinate edges
exactly once (§3.1.2 [`sec:fattening`]). -/
def footprintStackNeighbor (x : Square) (d : Fin 2) : Square :=
  x + if d = 0 then (1, 0) else (0, 1)

/-- Edges with both endpoints in `D‡`, Definition 3.1 [`def:footprint`]. Empty wall
stacks are allowed: an edge remains present when its two heights coincide. -/
def footprintStackEdges (D : Finset Square) : Finset (Square × Fin 2) :=
  ((footprintStackNeighborhood D).product Finset.univ).filter
    fun e => footprintStackNeighbor e.1 e.2 ∈ footprintStackNeighborhood D

theorem footprintStackEdges_card_le (D : Finset Square) :
    (footprintStackEdges D).card ≤ 50 * D.card := by
  calc
    _ ≤ ((footprintStackNeighborhood D).product (Finset.univ : Finset (Fin 2))).card :=
      Finset.card_filter_le _ _
    _ = (footprintStackNeighborhood D).card * 2 := by simp
    _ ≤ (25 * D.card) * 2 := Nat.mul_le_mul_right 2 (footprintStackNeighborhood_card_le D)
    _ = _ := by omega

/-- The complete wall interval across an edge, §3.1.2 [`sec:fattening`]. For a
monotone reference the height decreases across a positive coordinate edge. -/
def footprintStackLevels (φ : Cube → Bool) (e : Square × Fin 2) : Finset ℤ :=
  Finset.Ico (TiltedIsing.columnHeight φ (footprintStackNeighbor e.1 e.2))
    (TiltedIsing.columnHeight φ e.1)

theorem footprintStack_height_le (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (hmono : Monotone3 φ)
    (x : Square) (d : Fin 2) :
    TiltedIsing.columnHeight φ (footprintStackNeighbor x d) ≤
      TiltedIsing.columnHeight φ x := by
  have hocc : φ ((footprintStackNeighbor x d).1,
      (footprintStackNeighbor x d).2,
      TiltedIsing.columnHeight φ (footprintStackNeighbor x d) - 1) = true := by
    rw [hgraph]; simp
  have hm := hmono _ (if d = 0 then 0 else 1) hocc
  fin_cases d <;> simp [footprintStackNeighbor, TiltedIsing.unitVec] at hm <;>
    rw [hgraph] at hm <;> simpa [footprintStackNeighbor] using hm

/-- The complete stack has exactly the absolute height (column-charge)
difference prescribed in §3.1.2 [`sec:fattening`]. -/
theorem footprintStackLevels_card (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (hmono : Monotone3 φ)
    (e : Square × Fin 2) :
    (footprintStackLevels φ e).card =
      (TiltedIsing.columnHeight φ e.1 -
        TiltedIsing.columnHeight φ (footprintStackNeighbor e.1 e.2)).natAbs := by
  have hle := footprintStack_height_le φ hgraph hmono e.1 e.2
  simp only [footprintStackLevels, Int.card_Ico]
  omega

/-- Raw bond of a reference dot, §3.1.2 [`sec:fattening`]. -/
def footprintStackDot (φ : Cube → Bool) (x : Square) : Bond :=
  ((x.1, x.2, TiltedIsing.columnHeight φ x - 1), 2)

/-- Raw bond of one level of a complete reference wall, §3.1.2 [`sec:fattening`]. -/
def footprintStackBond (e : Square × Fin 2) (z : ℤ) : Bond :=
  ((e.1.1, e.1.2, z), if e.2 = 0 then 0 else 1)

/-- The dots and complete stacks of the footprint, without dropping any levels
or adding any faces (§3.1.2 [`sec:fattening`]). -/
def footprintStackBonds (φ : Cube → Bool) (D : Finset Square) : Finset Bond :=
  (footprintStackNeighborhood D).image (footprintStackDot φ) ∪
    (footprintStackEdges D).biUnion fun e =>
      (footprintStackLevels φ e).image (footprintStackBond e)

theorem footprintStackBond_injective (e : Square × Fin 2) :
    Function.Injective (footprintStackBond e) := by
  intro z w h
  exact congrArg (fun q : Bond => q.1.2.2) h

theorem footprintStack_wall_iff (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (e : Square × Fin 2) (z : ℤ) :
    IsSurfacePlaquette φ (footprintStackBond e z).1 (footprintStackBond e z).2 ↔
      z ∈ footprintStackLevels φ e := by
  have hg (x y z : ℤ) := hgraph (x, y) z
  rcases e with ⟨⟨x, y⟩, d⟩
  fin_cases d <;>
    simp [IsSurfacePlaquette, footprintStackBond, TiltedIsing.unitVec, hg,
      footprintStackLevels, footprintStackNeighbor, and_comm]

theorem footprintStack_dot_face (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (x : Square) :
    IsSurfacePlaquette φ (footprintStackDot φ x).1 (footprintStackDot φ x).2 := by
  have hg (a b z : ℤ) := hgraph (a, b) z
  simp [IsSurfacePlaquette, footprintStackDot, TiltedIsing.unitVec, hg]

/-- The explicit bond decomposition equals the footprint, §3.1.2 [`sec:fattening`]. -/
theorem footprintStackBonds_eq (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (D : Finset Square) :
    (footprintStackBonds φ D : Set Bond) =
      Subtype.val '' footprintPlaquettes φ (nbhd2 (D : Set Square)) := by
  classical
  ext b
  constructor
  · intro hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨⟨_, footprintStack_dot_face φ hgraph x⟩, ?_, rfl⟩
      change x ∈ nbhd2 (D : Set Square)
      rwa [← footprintStackNeighborhood_coe]
    · obtain ⟨e, he, hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨⟨_, (footprintStack_wall_iff φ hgraph e z).mpr hz⟩, ?_, rfl⟩
      have he' := Finset.mem_filter.mp he
      have hx := (Finset.mem_product.mp he'.1).1
      have hy := he'.2
      rw [← Finset.mem_coe, footprintStackNeighborhood_coe] at hx hy
      rcases e with ⟨⟨x, y⟩, d⟩
      fin_cases d <;>
        change (x, y) ∈ nbhd2 (D : Set Square) ∧ _ <;>
        simpa [footprintStackBond, squareOfCube, footprintStackNeighbor] using And.intro hx hy
  · rintro ⟨q, hq, rfl⟩
    rcases q with ⟨⟨⟨x, y, z⟩, i⟩, hface⟩
    fin_cases i
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨((x, y), 0), ?_, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
      · have hq' : (x, y) ∈ nbhd2 (D : Set Square) ∧
            (x + 1, y) ∈ nbhd2 (D : Set Square) := hq
        rw [footprintStackEdges, Finset.mem_filter]
        change ((x, y), (0 : Fin 2)) ∈ (footprintStackNeighborhood D).product Finset.univ ∧ _
        simpa [Finset.mem_product, footprintStackNeighbor,
          ← footprintStackNeighborhood_coe D] using hq'
      · exact (footprintStack_wall_iff φ hgraph ((x, y), 0) z).mp hface
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨((x, y), 1), ?_, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
      · have hq' : (x, y) ∈ nbhd2 (D : Set Square) ∧
            (x, y + 1) ∈ nbhd2 (D : Set Square) := hq
        rw [footprintStackEdges, Finset.mem_filter]
        change ((x, y), (1 : Fin 2)) ∈ (footprintStackNeighborhood D).product Finset.univ ∧ _
        simpa [Finset.mem_product, footprintStackNeighbor,
          ← footprintStackNeighborhood_coe D] using hq'
      · exact (footprintStack_wall_iff φ hgraph ((x, y), 1) z).mp hface
    · have hz : z = TiltedIsing.columnHeight φ (x, y) - 1 := by
        have hg (a b z : ℤ) := hgraph (a, b) z
        simp [IsSurfacePlaquette, TiltedIsing.unitVec, hg] at hface
        omega
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(x, y), ?_, ?_⟩
      · change (x, y) ∈ nbhd2 (D : Set Square) at hq
        rwa [← Finset.mem_coe, footprintStackNeighborhood_coe]
      · simp [footprintStackDot, hz]

theorem footprintStackBond_edge_injective {e f : Square × Fin 2} {z w : ℤ}
    (h : footprintStackBond e z = footprintStackBond f w) : e = f := by
  have hx := congrArg (fun q : Bond => q.1.1) h
  have hy := congrArg (fun q : Bond => q.1.2.1) h
  have hd := congrArg (fun q : Bond => q.2) h
  change e.1.1 = f.1.1 at hx
  change e.1.2 = f.1.2 at hy
  apply Prod.ext (Prod.ext hx hy)
  rcases e with ⟨x, d⟩
  rcases f with ⟨y, c⟩
  fin_cases d <;> fin_cases c <;> simp_all [footprintStackBond]

theorem footprintStackBonds_card (φ : Cube → Bool) (D : Finset Square) :
    (footprintStackBonds φ D).card = (footprintStackNeighborhood D).card +
      ∑ e ∈ footprintStackEdges D, (footprintStackLevels φ e).card := by
  classical
  have hd : Function.Injective (footprintStackDot φ) := by
    intro x y h
    exact Prod.ext (congrArg (fun q : Bond => q.1.1) h)
      (congrArg (fun q : Bond => q.1.2.1) h)
  have hw : (footprintStackEdges D : Set _).PairwiseDisjoint
      (fun e => (footprintStackLevels φ e).image (footprintStackBond e)) := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro b hb hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w, hw, h⟩ := Finset.mem_image.mp hc
    exact hef (footprintStackBond_edge_injective h.symm)
  have hsep : Disjoint ((footprintStackNeighborhood D).image (footprintStackDot φ))
      ((footprintStackEdges D).biUnion fun e =>
        (footprintStackLevels φ e).image (footprintStackBond e)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e, he, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hc
    have hi := congrArg (fun q : Bond => q.2) h
    rcases e with ⟨y, d⟩
    fin_cases d <;> simp [footprintStackBond, footprintStackDot] at hi
  rw [footprintStackBonds, Finset.card_union_of_disjoint hsep,
    Finset.card_image_of_injective _ hd, Finset.card_biUnion hw]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  exact Finset.card_image_of_injective _ (footprintStackBond_injective e)

/-- Raw-bond cardinality agrees with footprint plaquette cardinality. -/
theorem footprintStackBonds_card_eq_plaquettes (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (D : Finset Square) :
    (footprintStackBonds φ D).card =
      (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard := by
  calc
    _ = (footprintStackBonds φ D : Set Bond).ncard := (Set.ncard_coe_finset _).symm
    _ = (Subtype.val '' footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard :=
      congrArg Set.ncard (footprintStackBonds_eq φ hgraph D)
    _ = _ := Set.ncard_image_of_injective _ (Subtype.val_injective :
      Function.Injective (fun q : SurfacePlaquette φ => q.val))

/-- Every bad footprint has the quantitative stack mass asserted in §3.1.2 [`sec:fattening`]; the dot contribution costs at most `25 |D|`. -/
theorem footprintStack_bad_mass (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (D : Finset Square) (B : ℝ)
    (hbad : B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard) :
    (B - 25) * D.card ≤
      ∑ e ∈ footprintStackEdges D, ((footprintStackLevels φ e).card : ℝ) := by
  have hcard := footprintStackBonds_card φ D
  rw [footprintStackBonds_card_eq_plaquettes φ hgraph D] at hcard
  have hcard' : ((footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard : ℝ) =
      (footprintStackNeighborhood D).card +
        ∑ e ∈ footprintStackEdges D, ((footprintStackLevels φ e).card : ℝ) := by
    exact_mod_cast hcard
  have hneigh : ((footprintStackNeighborhood D).card : ℝ) ≤ 25 * D.card := by
    exact_mod_cast footprintStackNeighborhood_card_le D
  nlinarith

/-- A monotone reference with vertical ends is its column-height graph. -/
theorem footprintStack_graph (φ : Cube → Bool) (hmono : Monotone3 φ)
    (hends : HasFiberEnds 2 φ) : IsGraphConfiguration φ := by
  intro x z
  let ω := fiber 2 φ (x.1, x.2, 0)
  have hω : HasEnds ω := hends _
  have ha : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hm := hmono (x.1, x.2, k + 1) 2
    have hdrop : (x.1, x.2, k + 1) - TiltedIsing.unitVec 2 = (x.1, x.2, k) := by
      simp [TiltedIsing.unitVec]
    rw [hdrop] at hm
    change φ (x.1, x.2, k + 1) ≤ φ (x.1, x.2, k)
    cases hn : φ (x.1, x.2, k + 1) <;> simp_all)
  have h := congrFun (sorted_unique ω hω ω hω ha rfl) z
  have hc : charge ω = TiltedIsing.columnHeight φ x := charge_column_eq_columnHeight φ x
  simpa [ω, fiber, setCubeCoord, sorted, hc] using h

/-- For a bad nonempty support, one complete stack has length at least
`(B-25)/50`, making the long-stack assertion in §3.1.2 [`sec:fattening`] explicit. -/
theorem footprintStack_exists_long (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    (D : Finset Square) (hD : D.Nonempty) (B : ℝ) (hB : 25 < B)
    (hbad : B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard) :
    ∃ e ∈ footprintStackEdges D, B - 25 ≤ 50 * ((footprintStackLevels φ e).card : ℝ) := by
  have hm := footprintStack_bad_mass φ hgraph D B hbad
  have hpos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hE : (footprintStackEdges D).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hm
    simp only [Finset.sum_empty] at hm
    nlinarith
  by_contra h
  push_neg at h
  have hs : (∑ e ∈ footprintStackEdges D, 50 * ((footprintStackLevels φ e).card : ℝ)) <
      ∑ _e ∈ footprintStackEdges D, (B - 25) :=
    Finset.sum_lt_sum_of_nonempty hE h
  have hc : ((footprintStackEdges D).card : ℝ) ≤ 50 * D.card := by
    exact_mod_cast footprintStackEdges_card_le D
  simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  have hc' := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ B - 25)
  nlinarith

/-- `sec:fattening#footprint-stack-structure`, §3.1.2 [`sec:fattening`]. The
footprint is precisely its reference dots and complete wall stacks. The
last two clauses quantify the mass and the long stack forced by badness. -/
theorem footprintStackStructure (φ : Cube → Bool) (hmono : Monotone3 φ)
    (hends : HasFiberEnds 2 φ) (D : Finset Square) :
    (footprintStackNeighborhood D : Set Square) = nbhd2 (D : Set Square) ∧
    (footprintStackNeighborhood D).card ≤ 25 * D.card ∧
    (footprintStackEdges D).card ≤ 50 * D.card ∧
    (footprintStackBonds φ D : Set Bond) =
      Subtype.val '' footprintPlaquettes φ (nbhd2 (D : Set Square)) ∧
    (∀ e ∈ footprintStackEdges D, (footprintStackLevels φ e).card =
      (charge (fiber 2 φ (e.1.1, e.1.2, 0)) -
        charge (fiber 2 φ ((footprintStackNeighbor e.1 e.2).1,
          (footprintStackNeighbor e.1 e.2).2, 0))).natAbs) ∧
    (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard =
      (footprintStackNeighborhood D).card +
        ∑ e ∈ footprintStackEdges D, (footprintStackLevels φ e).card ∧
    (∀ B : ℝ,
      B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard →
      (B - 25) * D.card ≤
        ∑ e ∈ footprintStackEdges D, ((footprintStackLevels φ e).card : ℝ)) ∧
    (∀ B : ℝ, D.Nonempty → 25 < B →
      B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard →
      ∃ e ∈ footprintStackEdges D,
        B - 25 ≤ 50 * ((footprintStackLevels φ e).card : ℝ)) := by
  have hg := footprintStack_graph φ hmono hends
  refine ⟨footprintStackNeighborhood_coe D, footprintStackNeighborhood_card_le D,
    footprintStackEdges_card_le D, footprintStackBonds_eq φ hg D, ?_, ?_,
    footprintStack_bad_mass φ hg D, ?_⟩
  · intro e he
    simpa only [charge_column_eq_columnHeight] using footprintStackLevels_card φ hg hmono e
  · rw [← footprintStackBonds_card_eq_plaquettes φ hg D]
    exact footprintStackBonds_card φ D
  · intro B hD hB hbad
    exact footprintStack_exists_long φ hg D hD B hB hbad

end

end TiltedIsing.Impl.Lozenge

/-!
## `sec:fattening#footprint-stack-structure`

```lean
theorem footprintStackStructure (φ : Cube → Bool) (hmono : Monotone3 φ)
    (hends : HasFiberEnds 2 φ) (D : Finset Square) :
    (footprintStackNeighborhood D : Set Square) = nbhd2 (D : Set Square) ∧
    (footprintStackNeighborhood D).card ≤ 25 * D.card ∧
    (footprintStackEdges D).card ≤ 50 * D.card ∧
    (footprintStackBonds φ D : Set Bond) =
      Subtype.val '' footprintPlaquettes φ (nbhd2 (D : Set Square)) ∧
    (∀ e ∈ footprintStackEdges D, (footprintStackLevels φ e).card =
      (charge (fiber 2 φ (e.1.1, e.1.2, 0)) -
        charge (fiber 2 φ ((footprintStackNeighbor e.1 e.2).1,
          (footprintStackNeighbor e.1 e.2).2, 0))).natAbs) ∧
    (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard =
      (footprintStackNeighborhood D).card +
        ∑ e ∈ footprintStackEdges D, (footprintStackLevels φ e).card ∧
    (∀ B : ℝ,
      B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard →
      (B - 25) * D.card ≤
        ∑ e ∈ footprintStackEdges D, ((footprintStackLevels φ e).card : ℝ)) ∧
    (∀ B : ℝ, D.Nonempty → 25 < B →
      B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard →
      ∃ e ∈ footprintStackEdges D,
        B - 25 ≤ 50 * ((footprintStackLevels φ e).card : ℝ))
```

* Reference monotone surface: `φ`, `hmono`, `hends`; `footprintStack_graph`
  derives the height graph, with no extra graph or counting premise.
* Each support: `D : Finset Square` (connectedness is unnecessary for this decomposition).
* Dots in `D‡`: the neighborhood equality and its bound `≤ 25 * D.card`.
* Edges with both endpoints in `D‡`: `footprintStackEdges`, with bound `≤ 50 * D.card`.
* Complete stacks and no other plaquettes: the equality `footprintStackBonds = Subtype.val '' footprintPlaquettes`.
* Stack length is the absolute column magnetization difference: the `∀ e` clause uses `charge` of the two vertical fibers.
* Total size: the exact dot-plus-stack cardinality identity.
* Bad footprint mass: the `∀ B` clause bounds stack mass below by `(B - 25) * D.card`.
* Some stacks are long: for nonempty bad supports and `B > 25`, the last clause produces a stack of length at least `(B - 25)/50`.
* Constants 25 and 50 are absolute literals, independent of reference and support.
-/

/-!
Verification: `#print axioms TiltedIsing.Impl.Lozenge.footprintStackStructure`
returned `[propext, Classical.choice, Quot.sound]`.
-/
