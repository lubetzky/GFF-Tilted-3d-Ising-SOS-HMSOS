-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalMarkedCarrier

/-! # Source node the proof of Theorem 4.7 [`thm:history-rg-input`]

§4 [`sec:model-grassmann`], invoking the absolute overlapping-collection conditions
Definition 4.3 [`def:rg-admissible`]. The left side is the full partial-matching collection sum.
All bounds include noncontractible outputs. permits the size threshold
to depend on the fixed inverse temperature.
-/
@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance planarHistoryMarkedInputTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The canonical SOS coefficients and the fixed six-class witness family
satisfy every absolute marked-input clause, on the literal source carrier. -/
theorem sosMarkedInput_node :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun β : ℝ => historyRadius β / 2) atTop atTop ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
        (((sosCanonicalCoefficients K hK B P).2.1).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
        (((sosCanonicalCoefficients K hK B P).2.2).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.2) ∧
      (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
        sosCanonicalMarkedInsertion β root s U
          (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
          (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) =
        arbitraryMarkedThinCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
          (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
          (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) +
        arbitraryMarkedFatCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
          (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
          (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)) ∧
      ArbitraryMarkedPartialEnvelopeConclusion sosMarkedWitnessConstant β c (ε β)
        sosCanonicalMarkedReferences root s
        (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
        (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) := by
  obtain ⟨c, ε, hc, hε, hm⟩ := sosMarkedInput_canonicalPartialEnvelopes
  refine ⟨c, ε, hc, hε, ?_, ?_⟩
  · exact (witnessPowerScale_atTop (by norm_num)).atTop_div_const (by norm_num)
  intro K hK
  filter_upwards [hm K hK] with β hm
  obtain ⟨N₁, hN₁⟩ := hm
  obtain ⟨N₂, hN₂⟩ := sosCanonicalMarkedInsertion_eq_selected K hK β
  refine ⟨max N₁ N₂, ?_⟩
  intro n Θ₁ Θ₂ hn hs B root s
  obtain ⟨hrec, henv⟩ := hN₁ n Θ₁ Θ₂ ((le_max_left N₁ N₂).trans hn) hs B root s
  refine ⟨hrec, ?_, henv⟩
  intro U hU
  exact (hN₂ n Θ₁ Θ₂ ((le_max_right N₁ N₂).trans hn) hs B root s U).trans
    (henv.1 U hU).1

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryMarkedInput

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosMarkedInput_node`

```lean
theorem sosMarkedInput_node:
 ∃ (c: ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
 Tendsto (fun β : ℝ => historyRadius β / 2) atTop atTop ∧
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ),
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 (((sosCanonicalCoefficients K hK B P).2.1).toNNReal: ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
 (((sosCanonicalCoefficients K hK B P).2.2).toNNReal: ENNReal) = (sosCanonicalCoefficients K hK B P).2.2) ∧
 (∀ U: Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
 sosCanonicalMarkedInsertion β root s U
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) =
 arbitraryMarkedThinCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) +
 arbitraryMarkedFatCoefficient sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)) ∧
 ArbitraryMarkedPartialEnvelopeConclusion sosMarkedWitnessConstant β c (ε β)
 sosCanonicalMarkedReferences root s
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/

/-!
Source clause map, the proof of Theorem 4.7 [`thm:history-rg-input`] (§4 [`sec:model-grassmann`]),
`it:rg-marked` (Definition 4.3 [`def:rg-admissible`]), :
* No coefficient bounds or six-class geometry occur as hypotheses.
* `∃ c ε` with `0<c` and `Tendsto ε ... 0` provides absolute constants
 before all compact ranges, inverse temperatures, periods, roots and sizes.
* `Tendsto (fun β => historyRadius β/2) ... atTop` is `R'_β → ∞`.
* `∀ K hK; ∀ᶠ β; ∃ n₀; ∀ n Θ₁ Θ₂` is the standing admissible regime;
 places the large-period threshold after fixed beta.
* `∀ B root s` is the actual canonical coefficient at every root and size
 threshold. The theorem also allows `s=0`, stronger than source `s≥1`.
* The first conjunct gives exact nonnegative NNReal representatives of
 both literal ENNReal parts. Full = thin + fat is proved in
 `sosCanonicalCoefficients_eq_thin_add_fat` on the whole source carrier.
* The second conjunct identifies the literal all-partial-matching source
 overlap sum with its labelled thin and fat allocations. The collection
 carrier includes empty inner collections; patterns are counted once.
* `ArbitraryMarkedPartialEnvelopeConclusion` expands to the exact split,
 nonnegativity, thin exponent `-c*β^(3/10)*|U|`, fat rate `εβ*|U|`,
 vanishing unless rooted and `|U|≥max(s,Bβ)`, thin rooted count `729^m`,
 fat rooted count `exp(εβ*m)`, and `(εβ,Rβ/2)`-fatness on all connected
 partial output matchings. Its complete definition is in
 `RG/MarkedPartialEnvelopesNode.lean`.
* The fat count is stronger than `exp((εβ+C/n)*m)` with absolute `C=0`.
* No contractibility premise occurs, so noncontractible supports are included.
* The fixed witness family is literally `markedWitnessFamily
 sosMarkedWitnessConstant β`, definitionally `sosMarkedWitnessFamily β`.
-/
