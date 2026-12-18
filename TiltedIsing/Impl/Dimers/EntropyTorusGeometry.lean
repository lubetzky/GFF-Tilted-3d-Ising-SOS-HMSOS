-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusAsymptotic
import Mathlib.Tactic

/-!
# Boundary geometry for square blocks on the honeycomb torus

The finite collar is defined by endpoint collisions in black-orientation coordinates in
`EntropyTorusFinite`. This module compares that collar with the boundary layer of a coordinate
square, using the quotient honeycomb coordinates already used by the torus matching carrier
(the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG

/-- Integer coordinates in an `L × L` black-vertex square. -/
@[expose] def squareBlockCoordinates (L : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range L ×ˢ Finset.range L

/-- The same square with its coordinates regarded as honeycomb lattice coordinates. -/
@[expose] def squareBlockIntegerCoordinates (L : ℕ) : Finset (ℤ × ℤ) :=
  (squareBlockCoordinates L).image fun p => ((p.1 : ℤ), (p.2 : ℤ))

/-- The image of the coordinate square in the quotient honeycomb. -/
@[expose] def squareTorusRectBlock (n L : ℕ) :
    Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
  (squareBlockIntegerCoordinates L).image QuotientAddGroup.mk

/-- The six ordered pairs of distinct orientations, hence the six possible nonzero differences
between two neighboring white-endpoint offsets. -/
@[expose] def squareDistinctOrientationPairs : Finset (Fin 3 × Fin 3) :=
  {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)}

/-- Coordinates on the one-site boundary layer of a nonempty square. -/
@[expose] def squareBlockBoundaryCoordinates (L : ℕ) : Finset (ℕ × ℕ) :=
  (squareBlockCoordinates L).filter fun p =>
    p.1 = 0 ∨ p.1 + 1 = L ∨ p.2 = 0 ∨ p.2 + 1 = L

private theorem squareBlockBoundaryCoordinates_card_le (L : ℕ) :
    (squareBlockBoundaryCoordinates L).card ≤ 4 * L := by
  classical
  let left := ({0} : Finset ℕ) ×ˢ Finset.range L
  let right := ({L - 1} : Finset ℕ) ×ˢ Finset.range L
  let bottom := Finset.range L ×ˢ ({0} : Finset ℕ)
  let top := Finset.range L ×ˢ ({L - 1} : Finset ℕ)
  have hsub : squareBlockBoundaryCoordinates L ⊆ left ∪ right ∪ bottom ∪ top := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hbd⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    rcases hbd with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨by simpa [left] using h, hy⟩)))
    · have hL : 0 < L := by omega
      have hlast : p.1 = L - 1 := by omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨by simpa [right, hlast] using hx, hy⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨hx, by simpa [bottom] using h⟩))
    · have hL : 0 < L := by omega
      have hlast : p.2 = L - 1 := by omega
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨by simpa [top] using hx, by simpa [top, hlast] using hy⟩)
  calc
    (squareBlockBoundaryCoordinates L).card ≤ (left ∪ right ∪ bottom ∪ top).card :=
      Finset.card_le_card hsub
    _ ≤ left.card + right.card + bottom.card + top.card := by
      calc
        _ ≤ (left ∪ right ∪ bottom).card + top.card := Finset.card_union_le _ _
        _ ≤ (left ∪ right).card + bottom.card + top.card := by
          gcongr
          exact Finset.card_union_le _ _
        _ ≤ left.card + right.card + bottom.card + top.card := by
          gcongr
          exact Finset.card_union_le _ _
    _ = 4 * L := by simp [left, right, bottom, top, Finset.card_product]; omega

private theorem squareDistinctOrientationPairs_card :
    squareDistinctOrientationPairs.card = 6 := by
  norm_num [squareDistinctOrientationPairs]

private theorem squareBlock_boundary_of_small_shift (L : ℕ) (p : ℕ × ℕ)
    (δ : HexCoord) (hp : p ∈ squareBlockCoordinates L)
    (hδ₁ : -1 ≤ δ.1) (hδ₂ : δ.1 ≤ 1)
    (hδ₃ : -1 ≤ δ.2) (hδ₄ : δ.2 ≤ 1)
    (hout : (((p.1 : ℤ), (p.2 : ℤ)) + δ) ∉ squareBlockIntegerCoordinates L) :
    p ∈ squareBlockBoundaryCoordinates L := by
  by_contra hnotMem
  have hnot : ¬ (p.1 = 0 ∨ p.1 + 1 = L ∨ p.2 = 0 ∨ p.2 + 1 = L) := by
    intro hbd
    apply hnotMem
    rw [squareBlockBoundaryCoordinates, Finset.mem_filter]
    exact ⟨hp, hbd⟩
  push_neg at hnot
  have hpBounds : p.1 < L ∧ p.2 < L := by
    simpa [squareBlockCoordinates] using hp
  rcases hpBounds with ⟨hx, hy⟩
  have hxpos : 0 < p.1 := by omega
  have hypos : 0 < p.2 := by omega
  have hxinner : p.1 + 1 < L := by omega
  have hyinner : p.2 + 1 < L := by omega
  have hxcastpos : (1 : ℤ) ≤ (p.1 : ℤ) := by exact_mod_cast hxpos
  have hycastpos : (1 : ℤ) ≤ (p.2 : ℤ) := by exact_mod_cast hypos
  have hxcastinner : (p.1 : ℤ) + 1 < (L : ℤ) := by exact_mod_cast hxinner
  have hycastinner : (p.2 : ℤ) + 1 < (L : ℤ) := by exact_mod_cast hyinner
  have hxlo : 0 ≤ (p.1 : ℤ) + δ.1 := by linarith
  have hxhi : (p.1 : ℤ) + δ.1 < L := by linarith
  have hylo : 0 ≤ (p.2 : ℤ) + δ.2 := by linarith
  have hyhi : (p.2 : ℤ) + δ.2 < L := by linarith
  let x := Int.toNat ((p.1 : ℤ) + δ.1)
  let y := Int.toNat ((p.2 : ℤ) + δ.2)
  have hxcast : (x : ℤ) = (p.1 : ℤ) + δ.1 := Int.toNat_of_nonneg hxlo
  have hycast : (y : ℤ) = (p.2 : ℤ) + δ.2 := Int.toNat_of_nonneg hylo
  have hxrange : x < L := by omega
  have hyrange : y < L := by omega
  have hmem : (((p.1 : ℤ) + δ.1), ((p.2 : ℤ) + δ.2)) ∈
      squareBlockIntegerCoordinates L := by
    unfold squareBlockIntegerCoordinates squareBlockCoordinates
    apply Finset.mem_image.mpr
    refine ⟨(x, y), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hxrange, Finset.mem_range.mpr hyrange⟩, ?_⟩
    exact Prod.ext hxcast hycast
  exact hout hmem

/-- A point of the contact collar of the quotient image of a square is the image of a square
boundary coordinate together with one of the six nontrivial orientation differences. The
quotient can identify candidate images, which only decreases the cardinality. -/
theorem squareTorusBlackContactBoundary_card_le_rect_perimeter (n L : ℕ) :
    (squareTorusBlackContactBoundary n (squareTorusRectBlock n L)).card ≤ 24 * L := by
  classical
  let Candidates : Finset ((ℕ × ℕ) × (Fin 3 × Fin 3)) :=
    ((squareBlockBoundaryCoordinates L).product squareDistinctOrientationPairs)
  let imageCandidates : Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
    Candidates.image fun x => QuotientAddGroup.mk
      (((x.1.1 : ℤ), (x.1.2 : ℤ)) +
        (honeycombOffset x.2.1 - honeycombOffset x.2.2))
  have hsubset : squareTorusBlackContactBoundary n (squareTorusRectBlock n L) ⊆
      imageCandidates := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hnot, q, hq, i, j, heq⟩
    rcases Finset.mem_image.mp hq with ⟨pInt, hpInt, rfl⟩
    change pInt ∈ (squareBlockCoordinates L).image
      (fun p => ((p.1 : ℤ), (p.2 : ℤ))) at hpInt
    rcases Finset.mem_image.mp hpInt with ⟨pNat, hpNat, hpIntEq⟩
    cases hpIntEq
    have hij : i ≠ j := by
      intro h
      subst j
      have hqr : QuotientAddGroup.mk ((pNat.1 : ℤ), (pNat.2 : ℤ)) = r :=
        add_right_cancel heq
      exact hnot (hqr ▸ hq)
    have hshift : QuotientAddGroup.mk
        (((pNat.1 : ℤ), (pNat.2 : ℤ)) +
          (honeycombOffset i - honeycombOffset j)) = r := by
      have hsum : QuotientAddGroup.mk ((pNat.1 : ℤ), (pNat.2 : ℤ)) +
          QuotientAddGroup.mk (honeycombOffset i - honeycombOffset j) = r := by
        rw [QuotientAddGroup.mk_sub]
        calc
          QuotientAddGroup.mk ((pNat.1 : ℤ), (pNat.2 : ℤ)) +
              (QuotientAddGroup.mk (honeycombOffset i) -
                QuotientAddGroup.mk (honeycombOffset j)) =
              (QuotientAddGroup.mk ((pNat.1 : ℤ), (pNat.2 : ℤ)) +
                QuotientAddGroup.mk (honeycombOffset i)) -
                QuotientAddGroup.mk (honeycombOffset j) := by abel
          _ = r := by rw [heq]; abel
      simpa [QuotientAddGroup.mk_add] using hsum
    have hpboundary : pNat ∈ squareBlockBoundaryCoordinates L := by
      have hpShiftOutside :
          (((pNat.1 : ℤ), (pNat.2 : ℤ)) +
            (honeycombOffset i - honeycombOffset j)) ∉
          squareBlockIntegerCoordinates L := by
        intro hmem
        apply hnot
        apply Finset.mem_image.mpr
          ⟨((pNat.1 : ℤ), (pNat.2 : ℤ)) +
            (honeycombOffset i - honeycombOffset j), hmem, hshift⟩
      exact squareBlock_boundary_of_small_shift L pNat
        (honeycombOffset i - honeycombOffset j) hpNat
        (by fin_cases i <;> fin_cases j <;> norm_num [honeycombOffset])
        (by fin_cases i <;> fin_cases j <;> norm_num [honeycombOffset])
        (by fin_cases i <;> fin_cases j <;> norm_num [honeycombOffset])
        (by fin_cases i <;> fin_cases j <;> norm_num [honeycombOffset])
        hpShiftOutside
    have hijmem : (i, j) ∈ squareDistinctOrientationPairs := by
      fin_cases i <;> fin_cases j <;> simp_all [squareDistinctOrientationPairs]
    change r ∈ imageCandidates
    exact Finset.mem_image.mpr ⟨(pNat, (i, j)),
      Finset.mem_product.mpr ⟨hpboundary, hijmem⟩, hshift⟩
  calc
    (squareTorusBlackContactBoundary n (squareTorusRectBlock n L)).card ≤
        imageCandidates.card := Finset.card_le_card hsubset
    _ ≤ Candidates.card := Finset.card_image_le
    _ = (squareBlockBoundaryCoordinates L).card *
        squareDistinctOrientationPairs.card := by
          simp [Candidates, Finset.card_product]
    _ ≤ (4 * L) * 6 := Nat.mul_le_mul_right 6
      (squareBlockBoundaryCoordinates_card_le L)
    _ = 24 * L := by omega

/-- The conditional entropy of the orientations in a coordinate square, given its exact
contact collar, loses at most a linear boundary cost. -/
theorem squareTorusConditionalEntropy_block_given_rectCollar_ge
    (n : ℕ) (w : LiquidHoneycombWeights) (L : ℕ) :
    conditionalShannonEntropy
        (squareTorusBlockContactCollarLaw n w (squareTorusRectBlock n L)) ≥
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
        (24 * L : ℝ) * Real.log 3 := by
  have hbase := squareTorusConditionalEntropy_block_given_contactCollar_ge
    (n := n) w (squareTorusRectBlock n L)
  have hcollar := squareTorusBlackContactBoundary_card_le_rect_perimeter n L
  have hcollarReal :
      ((squareTorusBlackContactBoundary n (squareTorusRectBlock n L)).card : ℝ) ≤
        (24 * L : ℝ) := by exact_mod_cast hcollar
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith [mul_nonneg (sub_nonneg.mpr hcollarReal) hlog]

/-!
### Statement — `squareTorusConditionalEntropy_block_given_rectCollar_ge`

Lean statement, verbatim:

```lean
theorem squareTorusConditionalEntropy_block_given_rectCollar_ge
    (n : ℕ) (w : LiquidHoneycombWeights) (L : ℕ) :
    conditionalShannonEntropy
        (squareTorusBlockContactCollarLaw n w (squareTorusRectBlock n L)) ≥
      squareTorusRecordEntropy n w (squareTorusRectBlock n L) -
        (24 * L : ℝ) * Real.log 3
```

- Finite torus law: the unconditioned law encoded by `squareTorusBlockContactCollarLaw`.
- Block: the image of the `L × L` black-coordinate square in the existing quotient torus.
- Collar: the full contact-collar record from the finite endpoint-collision criterion.
- Geometric input: `squareTorusBlackContactBoundary_card_le_rect_perimeter` gives at most `24L`
  sites, so the ternary collar alphabet costs at most `24L log 3`.
- Conclusion: the finite collar conditional entropy is at least the block entropy minus a linear
  boundary term (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

/-!
### Statement — `squareTorusBlackContactBoundary_card_le_rect_perimeter`

Lean statement, verbatim:

```lean
theorem squareTorusBlackContactBoundary_card_le_rect_perimeter (n L : ℕ) :
    (squareTorusBlackContactBoundary n (squareTorusRectBlock n L)).card ≤ 24 * L
```

- Torus parameter: `n`; the carrier is the existing quotient `HexCoord ⧸ squareHoneycombPeriod n`.
- Square block: `squareTorusRectBlock n L`, the image of the black-coordinate `L × L` square.
- Contact collar: the existing endpoint-collision collar in `EntropyTorusFinite`.
- Conclusion: its cardinal is at most `24L`, from four boundary strips times six orientation
  differences. Quotient identifications can only lower this bound.
- Source relation: the proof of Lemma 5.3 [`lem:entropy-patch`]; the carrier and local collision criterion come from the
  square-honeycomb torus definitions.
-/

end TiltedIsing.Impl.Dimers

end
