-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusSetChain
public import TiltedIsing.Impl.Dimers.EntropyTorusGridPartition
import Mathlib.Tactic

/-!
# Entropy chain bound for the square-grid torus partition

The full torus record entropy dominates the sum of tile conditional entropies given each full
exterior record, plus the remainder entropy (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped BigOperators

/-- The finite torus entropy is at least the sum of the tile entropies conditioned on the full
complement of each tile, plus the entropy of the uncovered boundary strip. -/
theorem squareTorusMatchingEntropy_ge_gridConditionalSum (n L : ℕ)
    (hL : 0 < L) (w : LiquidHoneycombWeights) :
    squareTorusMatchingEntropy n w ≥
      (∑ ij : Fin ((n + 3) / L) × Fin ((n + 3) / L),
        squareTorusConditionalRecordEntropy n w
          (squareTorusGridBlock n L hL ij.1 ij.2)
          ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \
            squareTorusGridBlock n L hL ij.1 ij.2)) +
        squareTorusRecordEntropy n w (squareTorusGridRemainder n L hL) := by
  classical
  let I : Finset (Fin ((n + 3) / L) × Fin ((n + 3) / L)) := Finset.univ
  let B : Fin ((n + 3) / L) × Fin ((n + 3) / L) →
      Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
    fun ij => squareTorusGridBlock n L hL ij.1 ij.2
  let R := squareTorusGridRemainder n L hL
  have hcover : I.biUnion B ∪ R =
      (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) := by
    simpa [I, B, R, squareTorusGridBlockUnion] using squareTorusGrid_cover n L hL
  have hchain := squareTorusRecordEntropy_biUnion_ge_conditional n w I B R
  rw [hcover, ← squareTorusMatchingEntropy_eq_record_univ] at hchain
  have hterms :
      (∑ ij ∈ I, squareTorusConditionalRecordEntropy n w (B ij)
        ((I.erase ij).biUnion B ∪ R)) =
      ∑ ij : Fin ((n + 3) / L) × Fin ((n + 3) / L),
        squareTorusConditionalRecordEntropy n w (B ij)
          ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \
            B ij) := by
    apply Finset.sum_congr rfl
    intro ij hij
    rw [squareTorusGridBlock_complement n L hL ij]
  rw [hterms] at hchain
  simpa [I, B, R] using hchain

/-!
### Statement — `squareTorusMatchingEntropy_ge_gridConditionalSum`

Lean statement, verbatim:

```lean
theorem squareTorusMatchingEntropy_ge_gridConditionalSum (n L : ℕ)
    (hL : 0 < L) (w : LiquidHoneycombWeights) :
    squareTorusMatchingEntropy n w ≥
      (∑ ij : Fin ((n + 3) / L) × Fin ((n + 3) / L),
        squareTorusConditionalRecordEntropy n w
          (squareTorusGridBlock n L hL ij.1 ij.2)
          ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \
            squareTorusGridBlock n L hL ij.1 ij.2)) +
        squareTorusRecordEntropy n w (squareTorusGridRemainder n L hL)
```

- Tile family: every full `L × L` square in the quotient-coordinate grid.
- Conditioning record: the entire complement of that tile, identified with all other tiles
  and the uncovered remainder by `squareTorusGridBlock_complement`.
- Remainder: the boundary strip left after the full square tiles.
- Conclusion: the finite Shannon chain lower bound, before using the collar Markov equality.
  The subsequent `24L log 3` loss is a separate local-collar comparison.
-/

end TiltedIsing.Impl.Dimers

end
