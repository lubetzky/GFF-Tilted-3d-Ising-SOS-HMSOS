-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountBasic
public import TiltedIsing.Impl.Tetris.CorrectCountLocal
public import TiltedIsing.Impl.Tetris.CorrectCountCorner
public import TiltedIsing.Impl.Tetris.CorrectCountAssembly

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The activity of a finite defect support is the excess-weighted sum of its one-step
preimage counts (eq. (2.8) [`eq:activity`]). The excess index is natural, as in
`oneStepPreimageCount`; the extended sum retains infinity if it diverges. -/
noncomputable def defectActivity (β : ℝ) (h : Square → ℤ) (D : Finset Square) : ENNReal :=
  ∑' E : ℕ, (oneStepPreimageCount h D E : ENNReal) *
    ENNReal.ofReal (Real.exp (-β * (E : ℝ)))

end TiltedIsing.Impl.Tetris

end

/-!

All declarations below are in namespace `TiltedIsing.Impl.Tetris`.

The unconditional completed parts are finiteness, diagram encoding, local incidence totals,
the corner-order bound, the binomial product, decoration counting, the enumeration proposition,
the displayed bound, and energy parity. Reconstruction is used directly.
The SOS reference is an arbitrary integer height as in §1 [`sec:intro`]; the finite encodings
retain its reference-gradient budget.

## Statements

### `prop:correct-count#diagram-encoding` — `diagramEncoding_count`

```lean
theorem diagramEncoding_count (h: Square → ℤ) (D: Finset Square)
 (_hDne: D.Nonempty) (_hDconn: SqStarConnected (D: Set Square))
 (E: ℕ) (hE: 2 * D.card ≤ E):
 Fintype.card (DiagramSlot D) ≤ 5 * D.card ∧
 Fintype.card (DiagramAssignments D E) ≤ 2 ^ (3 * E) ∧
 ∀ s t: OneStepPreimages h D E,
 preimageDiagramAssignment h D E s = preimageDiagramAssignment h D E t →
 dots s.1 = dots t.1 ∧ interfaceArrowMultiplicity s.1 = interfaceArrowMultiplicity t.1
```

- Hypothesis h is the integer SOS height: `(h: Square → ℤ)`; no gradient restriction is imposed (§1 [`sec:intro`]).
- Hypothesis D is nonempty: `_hDne: D.Nonempty`.
- Hypothesis D is star-connected: `_hDconn: SqStarConnected (D: Set Square)`.
- Quantifier m=|D|: represented by `D.card`; E follows h,D and satisfies `hE`.
- Quantified nonnegative square and edge entries: `DiagramSlot D` is the disjoint union of D and its canonical incident edges.
- Total E/2: `DiagramAssignments D E` is the finite-support antidiagonal of that total; `preimageDiagramAssignment` extracts k_x=(dots−1)/2 and opposing-arrow minima.
- Conclusion at most 5m entries: first conjunct.
- Conclusion at most 2^(3E) assignments: second conjunct.
- Conclusion the assignment determines the diagram: final quantified implication on s,t, with equality of the entire dot and directed-arrow multiplicity functions.

### `prop:correct-count#local-count-totals` — `localCountTotals`

```lean
theorem localCountTotals (h: Square → ℤ) (σ : Cube → Bool)
 (hpre: IsAdmissiblePreimage σ h) (D: Finset Square)
 (hD: defectSupport σ = (D: Set Square)) (E: ℕ)
 (hE: preimageExcessOn σ D = E):
 (affectedVertices D).card ≤ 4 * D.card ∧ 4 * D.card ≤ 2 * E ∧
 (∑ v ∈ affectedVertices D, localDotCount σ v) ≤ 12 * E ∧
 (∑ v ∈ affectedVertices D, localArrowCount σ v) ≤
 2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp) + 2 * E
```

- Hypothesis one-step preimage of h: `hpre: IsAdmissiblePreimage σ h`.
- Hypothesis D is its support: `hD`.
- Quantified excess E: `hE`; E≥2|D| follows from `energyParity`, with no additional premise.
- Quantified affected vertices and d_v,a_v: the sums run over `affectedVertices D` with `localDotCount` and `localArrowCount`.
- Conclusion affected vertices ≤4m≤2E: first two conjuncts.
- Conclusion dot sum ≤12E: third conjunct.
- Conclusion arrow sum ≤2 Arr_h(D†)+2E: last conjunct; `defectNeighborhood_coe` proves that the finite carrier is exactly `nbhd1 D`.

### `prop:correct-count#binomial-product` — `binomialProduct`

```lean
theorem binomialProduct (h: Square → ℤ) (σ : Cube → Bool)
 (hpre: IsAdmissiblePreimage σ h) (D: Finset Square)
 (hD: defectSupport σ = (D: Set Square)) (E: ℕ)
 (hE: preimageExcessOn σ D = E):
 let A := 2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp)
 (∏ v ∈ affectedVertices D,
 8 ^ localDotCount σ v *
 Nat.choose (localArrowCount σ v + localDotCount σ v) (localDotCount σ v)) ≤
 2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) ∧
 2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) ≤
 2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E)
```

- Hypothesis fixed local counts from a preimage: h,σ,hpre,D,hD,E,hE fix all multiplicities.
- Quantified affected vertices: the product runs over `affectedVertices D`.
- Quantifier a=2 Arr_h(D†): local binding `A`.
- Conclusion first product bound: first conjunct, with 2^(36E) and choose(A+14E,12E).
- Conclusion padded bound: second conjunct, with 2^(50E) and choose(A+16E,16E).
- Constants: 36,14,12,50,16 are literal absolute natural constants.

### `prop:correct-count#energy-parity` — `energyParity`

```lean
theorem energyParity (σ : Cube → Bool) (h: Square → ℤ)
 (hpre: IsAdmissiblePreimage σ h) (D: Finset Square)
 (hD: (D: Set Square) = defectSupport σ):
 Even (preimageExcessOn σ D) ∧ 2 * D.card ≤ preimageExcessOn σ D
```

- Hypothesis admissible preimage: `hpre`.
- Hypothesis D is the defect support: `hD`.
- Quantified excess E: written as its defining value `preimageExcessOn σ D`.
- Conclusion evenness: first conjunct.
- Conclusion E≥2|D|: second conjunct.

## Completed corner and enumeration statements

The word codec is in `CorrectCountWords.lean`, the physical prefix-counter bridge in
`CorrectCountTrace.lean`, and the realizable-order injection in `CorrectCountDotFirst.lean`.
`realizableCornerOrderCode` injects the realizable orders into `CornerOrderCode` without
assuming the corner bound. The finite word code first records dot labels, end-of-tie bits,
and one token per arrow block. Consecutive arrow tokens record active-gap lengths; terminal
padding records unused-arrow slack. `decodeCornerWord_padded` recovers every realizable order.
The reindexing into `CornerOrderCode` uses `cornerWords_card_le` and `cornerOrderCode_card`.

### eq. (2.7) [`eq:dot-first`] — `dotFirst`

```lean
theorem dotFirst (v: Square) (multiplicity: DecoratedLetter → ℕ):
 (RealizableCornerOrders v multiplicity).ncard ≤
 8 ^ cornerMultiplicityDots multiplicity * Nat.choose
 (cornerMultiplicityArrows multiplicity + cornerMultiplicityDots multiplicity)
 (cornerMultiplicityDots multiplicity)
```

- Fixed corner v: `(v: Square)`.
- Fixed dot-and-arrow multiplicities: `(multiplicity: DecoratedLetter → ℕ)`.
- Quantified realizable weak orders: `RealizableCornerOrders v multiplicity`, whose witnesses are admissible interfaces with exactly these multiplicities.
- Dot and arrow totals d_v,a_v: `cornerMultiplicityDots multiplicity` and `cornerMultiplicityArrows multiplicity`.
- Conclusion: the `.ncard` bound is exactly `8^d_v * choose (a_v+d_v) d_v`.

### `prop:correct-count#decoration-count` — `decorationCount`

```lean
theorem decorationCount (h: Square → ℤ) (D: Finset Square)
 (_hDne: D.Nonempty) (_hDconn: SqStarConnected (D: Set Square))
 (E: ℕ) (hE: 2 * D.card ≤ E):
 oneStepPreimageCount h D E ≤
 2 ^ (53 * E) * Nat.choose
 (2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp) + 16 * E)
 (16 * E) ∧
 oneStepPreimageCount h D E ≤
 2 ^ (64 * E) * Nat.choose
 (2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp) + 16 * E)
 (16 * E) ∧
 ∀ s t: OneStepPreimages h D E,
 toDecoratedDotArrow s.1 s.2.1.1 = toDecoratedDotArrow t.1 t.2.1.1 → s = t
```

- SOS reference h: `(h: Square → ℤ)`.
- Nonempty star-connected support D with m squares: `D`, `_hDne`, `_hDconn`; m is `D.card`.
- Excess E≥2m: `E` and `hE`.
- The fixed multiplicities are counted by the finite diagram fibers in the proof; they are not an extra hypothesis.
- Quantifier a=2 Arr_h(D†): the literal expression `2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp)`.
- Conclusion count≤2^(53E) choose(a+16E,16E): first conjunct.
- Conclusion hence count≤2^(64E) choose(a+16E,16E): second conjunct.
- Conclusion uniqueness of a preimage from its decoration and prescribed charges: the final quantified implication on `s t: OneStepPreimages h D E`.

### `prop:correct-count` — `correctCount`

```lean
theorem correctCount (h: Square → ℤ) (D: Finset Square)
 (hDne: D.Nonempty) (hDconn: SqStarConnected (D: Set Square)):
 (∀ E: ℕ, 2 * D.card ≤ E →
 oneStepPreimageCount h D E ≤
 2 ^ (64 * E) * Nat.choose
 (2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp) + 16 * E)
 (16 * E)) ∧
 ∀ E: ℕ, Odd E ∨ E < 2 * D.card → oneStepPreimageCount h D E = 0
```

- SOS reference h first: `(h: Square → ℤ)`.
- Nonempty star-connected support D next: `D`, `hDne`, `hDconn`; m is `D.card`.
- For each E≥2m: first conjunct quantifies `∀ E: ℕ, 2 * D.card ≤ E →`.
- Enumeration conclusion: first conjunct bounds `oneStepPreimageCount h D E` by the displayed 2^(64E) binomial.
- For every odd E or E<2m: second conjunct quantifies `∀ E: ℕ, Odd E ∨ E < 2 * D.card →` independently of the upper-bound hypothesis.
- Vanishing conclusion: `oneStepPreimageCount h D E = 0`.

### `eq:correct-count` — `correctCount_bound`

```lean
theorem correctCount_bound (h: Square → ℤ) (D: Finset Square)
 (hDne: D.Nonempty) (hDconn: SqStarConnected (D: Set Square))
 (E: ℕ) (hE: 2 * D.card ≤ E):
 oneStepPreimageCount h D E ≤
 2 ^ (64 * E) * Nat.choose
 (2 * arrowsOn (sosSpin h) (defectNeighborhood D: Set Square) (by simp) + 16 * E)
 (16 * E)
```

- SOS reference h: `(h: Square → ℤ)`.
- Nonempty star-connected support D with m=|D|: `D`, `hDne`, `hDconn`, `D.card`.
- Quantified E≥2m: `E` and `hE`, after h and D.
- Conclusion N_h(D,E): `oneStepPreimageCount h D E`.
- Conclusion RHS: the literal `2 ^ (64 * E)` times the binomial with a=2 Arr_h(D†) and 16E.

### `cor:activities#activity` — `defectActivity`

```lean
noncomputable def defectActivity (β : ℝ) (h: Square → ℤ) (D: Finset Square): ENNReal :=
 ∑' E: ℕ, (oneStepPreimageCount h D E: ENNReal) *
 ENNReal.ofReal (Real.exp (-β * (E: ℝ)))
```

- Inverse temperature β: the first explicit parameter `(β : ℝ)`.
- Reference height h: the second explicit parameter `(h: Square → ℤ)`.
- Defect support D: the third explicit parameter `(D: Finset Square)`, the support carrier used
 by `oneStepPreimageCount`.
- `N_h(D,E)`: `oneStepPreimageCount h D E`, defined for each excess `E: ℕ`.
- Excess quantifier E: the index `E: ℕ` of the `tsum`.
- Weighted sum over excesses: the `ENNReal` `tsum` over `E: ℕ`, with each real Boltzmann
 factor embedded by `ENNReal.ofReal`; this retains `∞` if the series diverges.
- Conclusion: the definition of `z_{β,h}(D)` in the display at eq. (2.8) [`eq:activity`].

All eight node declarations are unconditional. The earlier helpers ending in
`of_cornerBounds` or `of_dotFirst` are retained as reusable lemmas, not claimed as additional
source declarations. `energyParity` and `oneStepPreimageCount_zero_of_badExcess` are unchanged.
Reconstruction is used directly; there is no reconstruction premise.

Files changed: `CorrectCountWords.lean`, `CorrectCountTrace.lean`,
`CorrectCountDotFirst.lean`, `CorrectCountAssembly.lean`, and this file.

The proof encodes dot labels and ties, recovers arrow blocks from prefix parities, pads
unused arrow tokens, and injects the result into the finite stars-and-bars carrier. The
existing finite-fiber multiplication and reconstruction then give the sharp 2^(53E) count,
the displayed 2^(64E) bound, and the odd/small-excess vanishing clauses.

Intermediate targeted
builds of `CorrectCountWords`, `CorrectCountTrace`, and `CorrectCountDotFirst` were used
while resolving proof obligations; no incomplete proofs remain.

It was deleted after checking. Exact dependency output:

```text
'TiltedIsing.Impl.Tetris.diagramEncoding_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.localCountTotals' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.dotFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.binomialProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.decorationCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.correctCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.correctCount_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.energyParity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.realizableCornerOrderCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.realizableCornerOrder_word_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.Tetris.decoratedCornerOrder_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.oneStepPreimages_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.oneStepPreimageCount_zero_of_badExcess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
-/

public section
end
