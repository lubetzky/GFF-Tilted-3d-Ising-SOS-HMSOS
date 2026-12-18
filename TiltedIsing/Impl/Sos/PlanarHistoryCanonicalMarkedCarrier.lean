-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalMarkedEnvelopes

/-! # The unrestricted source overlap carrier (Definition 4.3 [`def:rg-admissible`])

Ordinary patterns are connected partial matchings. The physical-reference
filter is removed by proving its excluded canonical activities zero.
-/
@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalMarkedCarrierEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalMarkedCarrierFinite (n Θ₁ Θ₂ : ℕ+) : Fintype (PeriodicTile n Θ₁ Θ₂) := Fintype.ofFinite _

local instance canonicalMarkedCarrierVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- All ordinary connected partial matchings, without a containing reference. -/
def sosCanonicalMarkedPatterns (n Θ₁ Θ₂ : ℕ+) : Finset (Finset (PeriodicTile n Θ₁ Θ₂)) :=
  Finset.univ.filter fun P => P.Nonempty ∧ PeriodicBlackAnchored P ∧
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ P) ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected

/-- The literal unordered overlap collections, allowing the empty collection. -/
def sosCanonicalMarkedOverlapCollections {n Θ₁ Θ₂ : ℕ+}
    (W U : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :=
  ((((sosCanonicalMarkedPatterns n Θ₁ Θ₂).filter (fun P => P ⊆ U)).powerset).filter
    (fun F => ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint
      (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q))).filter
    (fun F => (∀ P ∈ F, (periodicPatternSupport n Θ₁ Θ₂ P ∩
      periodicPatternSupport n Θ₁ Θ₂ W).Nonempty) ∧ W ∪ F.biUnion id = U)

/-- The source nonnegative absolute insertion, with already summed activities. -/
def sosCanonicalMarkedInsertion {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : ℝ :=
  ∑ W ∈ periodicMarkedWitnessesIn sosMarkedWitnessConstant β root s U,
    ∑ F ∈ sosCanonicalMarkedOverlapCollections W U,
      ∏ P ∈ F, ((ct P : ℝ) + (cf P : ℝ))

/-- Physical containing references select a subfamily of the source carrier. -/
theorem planarHistory_markedPatterns_subset {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂) :
    periodicMarkedPatterns ρ ⊆ sosCanonicalMarkedPatterns n Θ₁ Θ₂ := by
  intro P hP
  obtain ⟨hb, hm⟩ := arbitraryMarkedPattern_properties ρ hP
  unfold sosCanonicalMarkedPatterns
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨periodicMarkedPatterns_nonempty ρ hP, hb, hm,
    planarHistory_markedPattern_connected ρ hP⟩

/-- Membership in the literal source overlap carrier. -/
theorem planarHistory_mem_sourceOverlap {n Θ₁ Θ₂ : ℕ+}
    (W U : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :
    F ∈ sosCanonicalMarkedOverlapCollections W U ↔
      (∀ P ∈ F, P ∈ sosCanonicalMarkedPatterns n Θ₁ Θ₂ ∧ P ⊆ U) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint
        (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)) ∧
      (∀ P ∈ F, (periodicPatternSupport n Θ₁ Θ₂ P ∩
        periodicPatternSupport n Θ₁ Θ₂ W).Nonempty) ∧ W ∪ F.biUnion id = U := by
  simp only [sosCanonicalMarkedOverlapCollections, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_iff]
  tauto

/-- Membership in the periodic implementation's overlap carrier. -/
theorem planarHistory_mem_periodicOverlap {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (W U : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :
    F ∈ periodicMarkedOverlapCollections ρ W U ↔
      (∀ P ∈ F, P ∈ periodicMarkedPatterns ρ ∧ P ⊆ U) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint
        (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)) ∧
      (∀ P ∈ F, (periodicPatternSupport n Θ₁ Θ₂ P ∩
        periodicPatternSupport n Θ₁ Θ₂ W).Nonempty) ∧ W ∪ F.biUnion id = U := by
  simp only [periodicMarkedOverlapCollections, periodicMarkedDisjointCollections,
    Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  tauto

/-- Containment, nonemptiness and connectedness suffice for membership. -/
theorem planarHistory_mem_markedPatterns {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hne : P.Nonempty)
    (hs : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (ρ P).spin)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    P ∈ periodicMarkedPatterns ρ := by
  unfold periodicMarkedPatterns
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hne, hs, hc⟩

/-- Removing zero activities from the full source collection sum changes nothing. -/
theorem planarHistory_markedInsertion_restrict {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (hz : ∀ P ∈ sosCanonicalMarkedPatterns n Θ₁ Θ₂, P ∉ periodicMarkedPatterns ρ →
      (ct P : ℝ) + (cf P : ℝ) = 0) (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosCanonicalMarkedInsertion β root s U ct cf =
      arbitraryMarkedEnhancedInsertion sosMarkedWitnessConstant β ρ root s U ct cf 0 := by
  unfold sosCanonicalMarkedInsertion arbitraryMarkedEnhancedInsertion
  apply Finset.sum_congr rfl
  intro W hW
  have hsub : periodicMarkedOverlapCollections ρ W U ⊆ sosCanonicalMarkedOverlapCollections W U := by
    intro F hF
    obtain ⟨hm, hd, ho, hu⟩ := (planarHistory_mem_periodicOverlap ρ W U F).mp hF
    apply (planarHistory_mem_sourceOverlap W U F).mpr
    exact ⟨fun P hp => ⟨planarHistory_markedPatterns_subset ρ (hm P hp).1, (hm P hp).2⟩,
      hd, ho, hu⟩
  simp only [zero_mul, zero_div, Real.exp_zero, mul_one]
  symm
  apply Finset.sum_subset hsub
  intro F hF hn
  obtain ⟨hm, hd, ho, hu⟩ := (planarHistory_mem_sourceOverlap W U F).mp hF
  have hex : ∃ P ∈ F, P ∉ periodicMarkedPatterns ρ := by
    by_contra! h
    exact hn ((planarHistory_mem_periodicOverlap ρ W U F).mpr
      ⟨fun P hp => ⟨h P hp, (hm P hp).2⟩, hd, ho, hu⟩)
  obtain ⟨P, hp, hn⟩ := hex
  exact Finset.prod_eq_zero hp (hz P (hm P hp).1 hn)

/-- The canonical insertion is the literal source sum over all partial matchings.
Its physical-reference implementation agrees at the derived size threshold. -/
theorem sosCanonicalMarkedInsertion_eq_selected (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      sosCanonicalMarkedInsertion β root s U
        (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
        (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) =
      arbitraryMarkedEnhancedInsertion sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
        (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
        (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) 0 := by
  obtain ⟨N, hN⟩ := sosCanonicalCoefficients_parts_eq_selected K hK β
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs B root s U
  apply planarHistory_markedInsertion_restrict
  intro P hp hnot
  have hpdata := hp
  simp only [sosCanonicalMarkedPatterns, Finset.mem_filter, Finset.mem_univ, true_and] at hpdata
  have hc := hpdata.2.2.2
  have he : ¬ Nonempty (SosCanonicalTorusExtension P) := by
    intro he
    apply hnot
    exact planarHistory_mem_markedPatterns sosCanonicalMarkedReferences P hpdata.1
      ((sosCanonicalMarkedReferences_compatible_iff P).mpr he) hc
  have hh := hN n Θ₁ Θ₂ hn hs B P hc
  have hz : (sosCanonicalCoefficients K hK B P).2 = (0,0) := hh.trans (by
    simp only [sosCanonicalSelectedCoefficientReference, dif_neg he, sosSelectedPeriodicParts])
  have ht := congrArg Prod.fst hz
  have hf := congrArg Prod.snd hz
  simp only [ht, hf, ENNReal.toNNReal_zero, NNReal.coe_zero, add_zero]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalMarkedCarrier

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosCanonicalMarkedPatterns`

```lean
def sosCanonicalMarkedPatterns (n Θ₁ Θ₂ : ℕ+): Finset (Finset (PeriodicTile n Θ₁ Θ₂))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalMarkedOverlapCollections`

```lean
def sosCanonicalMarkedOverlapCollections {n Θ₁ Θ₂ : ℕ+}
 (W U: Finset (PeriodicTile n Θ₁ Θ₂)): Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalMarkedInsertion`

```lean
def sosCanonicalMarkedInsertion {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)) (ct cf: Finset (PeriodicTile n Θ₁ Θ₂) → NNReal): ℝ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_markedPatterns_subset`

```lean
theorem planarHistory_markedPatterns_subset {n Θ₁ Θ₂ : ℕ+}
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂):
 periodicMarkedPatterns ρ ⊆ sosCanonicalMarkedPatterns n Θ₁ Θ₂
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_markedInsertion_restrict`

```lean
theorem planarHistory_markedInsertion_restrict {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (ct cf: Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
 (hz: ∀ P ∈ sosCanonicalMarkedPatterns n Θ₁ Θ₂, P ∉ periodicMarkedPatterns ρ →
 (ct P: ℝ) + (cf P: ℝ) = 0) (U: Finset (PeriodicTile n Θ₁ Θ₂)):
 sosCanonicalMarkedInsertion β root s U ct cf =
 arbitraryMarkedEnhancedInsertion sosMarkedWitnessConstant β ρ root s U ct cf 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosCanonicalMarkedInsertion_eq_selected`

```lean
theorem sosCanonicalMarkedInsertion_eq_selected (K: Set (ℝ × ℝ))
 (hK: CompactPositiveSlopes K) (β : ℝ):
 ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (U: Finset (PeriodicTile n Θ₁ Θ₂)),
 sosCanonicalMarkedInsertion β root s U
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) =
 arbitraryMarkedEnhancedInsertion sosMarkedWitnessConstant β sosCanonicalMarkedReferences root s U
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/

/-!
Carrier clause map (Definition 4.4 [`def:rg-witness`]):
* `sosCanonicalMarkedPatterns` ranges over all nonempty black-anchored,
  connected partial matchings, without a physical-extension condition.
* `sosCanonicalMarkedOverlapCollections` encodes unordered pairwise
  support-disjoint ordinary inputs inside U, each meeting W, with exact
  reconstruction `W ∪ ⋃P = U`. Powersets include the empty collection.
* `sosCanonicalMarkedInsertion` sums actual witnesses rooted at x and of
  size at least s, contained in U, then the literal source product.
* `sosCanonicalMarkedInsertion_eq_selected` has no extendability premise;
  at the derived size threshold, excluded canonical parts are proved zero.
-/

/-!
## Overlap membership helpers

```lean
theorem planarHistory_mem_sourceOverlap {n Θ₁ Θ₂ : ℕ+}
    (W U : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :
    F ∈ sosCanonicalMarkedOverlapCollections W U ↔
      (∀ P ∈ F, P ∈ sosCanonicalMarkedPatterns n Θ₁ Θ₂ ∧ P ⊆ U) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint
        (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)) ∧
      (∀ P ∈ F, (periodicPatternSupport n Θ₁ Θ₂ P ∩
        periodicPatternSupport n Θ₁ Θ₂ W).Nonempty) ∧ W ∪ F.biUnion id = U
```

The displayed universal periods and finite patterns are arbitrary. The equivalence
unfolds exactly the source carrier tests; the final implication assembles them.

```lean
theorem planarHistory_mem_periodicOverlap {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (W U : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :
    F ∈ periodicMarkedOverlapCollections ρ W U ↔
      (∀ P ∈ F, P ∈ periodicMarkedPatterns ρ ∧ P ⊆ U) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint
        (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)) ∧
      (∀ P ∈ F, (periodicPatternSupport n Θ₁ Θ₂ P ∩
        periodicPatternSupport n Θ₁ Θ₂ W).Nonempty) ∧ W ∪ F.biUnion id = U
```

The displayed universal periods and finite patterns are arbitrary. The equivalence
unfolds exactly the source carrier tests; the final implication assembles them.

```lean
theorem planarHistory_mem_markedPatterns {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hne : P.Nonempty)
    (hs : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (ρ P).spin)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    P ∈ periodicMarkedPatterns ρ
```

The displayed universal periods and finite patterns are arbitrary. The equivalence
unfolds exactly the source carrier tests; the final implication assembles them.
-/
