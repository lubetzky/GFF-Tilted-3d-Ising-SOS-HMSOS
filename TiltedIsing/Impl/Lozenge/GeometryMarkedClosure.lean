-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedWitnessFamily

/-!
# Classwise unions in marked collections

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] unites the radius-R cores separately in each of the six
fixed classes. The index includes the witness and the fat constituents;
no disjointness between their cores or closures is required.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- Quotient tiling closure commutes with every finite union, including
an empty family (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem quotientTilingClosureSupport_finite_iUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (A : ι → Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    quotientTilingClosureSupport n Θ₁ Θ₂ φ (⋃ j, A j) =
      Finset.univ.biUnion (fun j => quotientTilingClosureSupport n Θ₁ Θ₂ φ (A j)) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨u, e, he, hu, hq⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mp hv
    rw [Set.preimage_iUnion, tilingClosure_iUnion] at he
    obtain ⟨j, hej⟩ := Set.mem_iUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mpr ⟨u, e, hej, hu, hq⟩⟩
  · intro hv
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, e, he, hu, hq⟩ := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mp hvj
    apply (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ _ v).mpr
    refine ⟨u, e, ?_, hu, hq⟩
    rw [Set.preimage_iUnion, tilingClosure_iUnion]
    exact Set.mem_iUnion.mpr ⟨j, he⟩

/-- Selecting a fixed exceptional orientation commutes with a finite
union; overlaps are counted just once (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem periodicOrientedTiles_biUnion {ι : Type*} [Fintype ι]
    {L : AddSubgroup HexCoord} [DecidableEq (Sym2 (QuotientHexVertex L))] (o : Fin 3)
    (P : ι → Finset (Sym2 (QuotientHexVertex L))) :
    periodicOrientedTiles o (Finset.univ.biUnion P) =
      Finset.univ.biUnion (fun j => periodicOrientedTiles o (P j)) := by
  classical
  ext e
  simp only [periodicOrientedTiles, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ]
  aesop

/-- Endpoint support commutes with a finite union of actual patterns. -/
theorem markedPatternSupport_biUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+)
    (P : ι → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    TorusPatterns.lozengePatternSupport (Finset.univ.biUnion P) =
      Finset.univ.biUnion (fun j => TorusPatterns.lozengePatternSupport (P j)) := by
  classical
  ext v
  simp only [TorusPatterns.lozengePatternSupport, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  aesop

/-- `lem:marked-union-envelopes#closure-union`, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
For every finite family of cores in the fixed tiling, closure commutes
with classwise union, and the actual exceptional-tile count is
subadditive. Taking the index to include the witness and every
fat-labelled constituent is exactly the union used in the source.
The statement holds for arbitrary cores, hence also radius-R ball cores. -/
theorem markedUnionEnvelopes_closureUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (A : ι → Fin 6 → Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (P : ι → Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (o : Fin 6 → Fin 3)
    (hP : ∀ j i, TorusPatterns.lozengePatternSupport (P j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ (A j i)) :
    (∀ i, TorusPatterns.lozengePatternSupport (Finset.univ.biUnion (fun j => P j i)) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ (⋃ j, A j i)) ∧
    (∀ i, (periodicOrientedTiles (o i) (Finset.univ.biUnion (fun j => P j i))).card ≤
      ∑ j, (periodicOrientedTiles (o i) (P j i)).card) := by
  classical
  constructor
  · intro i
    rw [markedPatternSupport_biUnion, quotientTilingClosureSupport_finite_iUnion]
    congr 1
    funext j
    exact hP j i
  · intro i
    rw [periodicOrientedTiles_biUnion]
    exact Finset.card_biUnion_le

/-- Summing the six classwise exceptional counts loses no factor for
intersections of constituents (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedClassExceptional_sum_le {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+)
    (P : ι → Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (o : Fin 6 → Fin 3) :
    (∑ i : Fin 6, (periodicOrientedTiles (o i)
      (Finset.univ.biUnion (fun j => P j i))).card) ≤
      ∑ j, ∑ i : Fin 6, (periodicOrientedTiles (o i) (P j i)).card := by
  classical
  calc
    _ ≤ ∑ i : Fin 6, ∑ j, (periodicOrientedTiles (o i) (P j i)).card := by
      apply Finset.sum_le_sum
      intro i _
      rw [periodicOrientedTiles_biUnion]
      exact Finset.card_biUnion_le
    _ = _ := Finset.sum_comm

/-- The quantitative class-union bound used in the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
The source gives a total constituent size at most twice the union size;
this helper retains any multiplicity bound `a`, in particular `a = 2`.
The constituent bounds refer to actual tiles, not chosen encodings. -/
theorem markedClassExceptional_bound_of_sizeSum {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+)
    (P : ι → Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (o : Fin 6 → Fin 3) (s : ι → ℕ) (κ a m : ℝ) (hκ : 0 ≤ κ)
    (hP : ∀ j, (∑ i : Fin 6, ((periodicOrientedTiles (o i) (P j i)).card : ℝ)) ≤ κ * s j)
    (hs : (∑ j, (s j : ℝ)) ≤ a * m) :
    (∑ i : Fin 6, ((periodicOrientedTiles (o i)
      (Finset.univ.biUnion (fun j => P j i))).card : ℝ)) ≤ a * κ * m := by
  classical
  have hc := markedClassExceptional_sum_le n Θ₁ Θ₂ P o
  have hc' : (∑ i : Fin 6, ((periodicOrientedTiles (o i)
      (Finset.univ.biUnion (fun j => P j i))).card : ℝ)) ≤
      ∑ j, ∑ i : Fin 6, ((periodicOrientedTiles (o i) (P j i)).card : ℝ) := by
    exact_mod_cast hc
  calc
    _ ≤ ∑ j, ∑ i : Fin 6, ((periodicOrientedTiles (o i) (P j i)).card : ℝ) := hc'
    _ ≤ ∑ j, κ * s j := Finset.sum_le_sum (fun j _ => hP j)
    _ = κ * ∑ j, (s j : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ κ * (a * m) := mul_le_mul_of_nonneg_left hs hκ
    _ = a * κ * m := by ring

/-- The removed pieces and thin tiles form a set union, so their count
is bounded by the sum of their constituent counts (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]).
This allows precisely the enlarged remainder for each constituent. -/
theorem markedRemainder_bound_of_sizeSum {ι : Type*} [Fintype ι]
    {α : Type*} [DecidableEq α] (E : ι → Finset α) (G : Finset α)
    (s : ι → ℕ) (δ d a m : ℝ) (hδ : 0 ≤ δ)
    (hE : ∀ j, (E j).card ≤ δ * s j)
    (hG : (G.card : ℝ) ≤ d * m) (hs : (∑ j, (s j : ℝ)) ≤ a * m) :
    ((G ∪ Finset.univ.biUnion E).card : ℝ) ≤ (d + a * δ) * m := by
  classical
  have hcard : ((G ∪ Finset.univ.biUnion E).card : ℝ) ≤
      G.card + ∑ j, ((E j).card : ℝ) := by
    exact_mod_cast (Finset.card_union_le G (Finset.univ.biUnion E)).trans
      (Nat.add_le_add_left Finset.card_biUnion_le G.card)
  calc
    _ ≤ G.card + ∑ j, ((E j).card : ℝ) := hcard
    _ ≤ d * m + ∑ j, δ * s j := add_le_add hG (Finset.sum_le_sum (fun j _ => hE j))
    _ = d * m + δ * ∑ j, (s j : ℝ) := by rw [Finset.mul_sum]
    _ ≤ d * m + δ * (a * m) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hδ)
    _ = (d + a * δ) * m := by ring

end
end TiltedIsing.Impl.Lozenge

/-!
## `lem:marked-union-envelopes#closure-union`

```lean
theorem markedUnionEnvelopes_closureUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (A : ι → Fin 6 → Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (P : ι → Fin 6 → Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (o : Fin 6 → Fin 3)
    (hP : ∀ j i, TorusPatterns.lozengePatternSupport (P j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ (A j i)) :
    (∀ i, TorusPatterns.lozengePatternSupport (Finset.univ.biUnion (fun j => P j i)) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ (⋃ j, A j i)) ∧
    (∀ i, (periodicOrientedTiles (o i) (Finset.univ.biUnion (fun j => P j i))).card ≤
      ∑ j, (periodicOrientedTiles (o i) (P j i)).card)
```

* Witness and fat-labelled constituents with chosen six-class core
  representations: the finite index `ι`, cores `A`, class patterns `P`,
  and their closure identifications `hP`.
* The common reference tiling: `φ`, used in every closure identification.
* Every classwise union: `∀ i`, with `i : Fin 6`.
* Fixed exceptional orientation for each class: `o : Fin 6 → Fin 3`.
* Closure commutes with union: the first conjunct identifies the actual
  united class pattern with the tiling closure of the united core.
* Exceptional count bounded by constituent sum: the second conjunct.
* Constants: none. Ball-core radius and representation budgets play no
  role in this identity; the statement holds for arbitrary finite cores.

The two quantitative helpers below the node additionally implement the
size-sum argument of the proof of Lemma 4.12 [`lem:marked-union-envelopes`], with any multiplicity factor `a`;
the source uses `a = 2`. These are helpers, not further source nodes.

-/
