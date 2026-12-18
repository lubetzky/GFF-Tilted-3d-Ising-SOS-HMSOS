-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSelection
public import TiltedIsing.Impl.RG.MarkedPartialEnvelopesNode

/-! # Canonical SOS marked envelopes on unrestricted partial output matchings

§4 [`sec:model-grassmann`]. The actual canonical parts, rather than
periodic surrogates, enter every activity. Derived local realizations
identify their nonzero connected carrier with actual reference selection.
All merged output geometry and counts use the unrestricted partial carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance planarHistoryCanonicalMarkedEnvelopesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Connectedness is part of ordinary-pattern membership. -/
theorem planarHistory_markedPattern_connected {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : P ∈ periodicMarkedPatterns ρ) :
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
  unfold periodicMarkedPatterns at hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
  exact hP.2.2

/-- Transfer of the three source input estimates across exact part equality. -/
theorem planarHistory_markedInput_of_parts {n Θ₁ Θ₂ : ℕ+} {β C : ℝ}
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (hb : ∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
      (sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P).1 ≤
        ENNReal.ofReal (Real.exp (-(1/4:ℝ)*β^(2/5:ℝ)*P.card)) ∧
      (sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P).2 ≤
        ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*P.card)) ∧
      ((sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P).2 ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂))
    (he : ∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      (sosCanonicalCoefficients K hK B P).2 =
        sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P) :
    ArbitraryMarkedInput sosMarkedWitnessConstant β ((1/4:ℝ)*β^(2/5:ℝ))
      (C*Real.exp (-β/64)) sosCanonicalMarkedReferences
      (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
      (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) := by
  constructor
  · intro P hP
    have heq := congrArg Prod.fst (he P (planarHistory_markedPattern_connected sosCanonicalMarkedReferences hP))
    change ((sosCanonicalCoefficients K hK B P).2.1).toReal ≤ _
    rw [heq]
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_assoc, neg_mul] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb P).1
  · intro P hP
    have heq := congrArg Prod.snd (he P (planarHistory_markedPattern_connected sosCanonicalMarkedReferences hP))
    change ((sosCanonicalCoefficients K hK B P).2.2).toReal ≤ _
    rw [heq]
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_assoc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb P).2.1
  · intro P hP hne
    have heq := congrArg Prod.snd (he P (planarHistory_markedPattern_connected sosCanonicalMarkedReferences hP))
    apply (hb P).2.2
    intro hz
    have hzero : (sosCanonicalCoefficients K hK B P).2.2 = 0 := heq.trans hz
    exact hne (by rw [hzero]; rfl)

/-- The actual canonical SOS parts satisfy every numerical, rooted-count,
support-vanishing and fatness clause on all connected partial output
matchings. The coefficient recovery equalities retain the exact literal
ENNReal history sums on every input pattern and every canonical sector. -/
theorem sosMarkedInput_canonicalPartialEnvelopes :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
        (((sosCanonicalCoefficients K hK B P).2.1).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
        (((sosCanonicalCoefficients K hK B P).2.2).toNNReal : ENNReal) = (sosCanonicalCoefficients K hK B P).2.2) ∧
      ArbitraryMarkedPartialEnvelopeConclusion sosMarkedWitnessConstant β c (ε β)
        sosCanonicalMarkedReferences root s
        (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
        (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosSelectedPeriodicParts_bounds
  let e₀ := fun β : ℝ => C * Real.exp (-β/64)
  have he₀ : Tendsto e₀ atTop (𝓝 0) := by
    simpa only [e₀, neg_div, mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 64))).const_mul C
  obtain ⟨η, ε, hη, hε, hm⟩ := markedUnionEnvelopes_arbitraryPartialMatching
    sosMarkedWitnessConstant (1/4:ℝ) sosMarkedWitnessConstant_properties.1.le (by norm_num) e₀ he₀
  refine ⟨1/16, ε, by norm_num, hε, ?_⟩
  intro K hK
  filter_upwards [hm, hb, sosMarkedInput_periodicUnionScales 1 η (by norm_num) hη,
    sosCanonicalCoefficients_recovery] with β hm hb hsc hrec
  obtain ⟨N₁, hN₁⟩ := hsc
  obtain ⟨N₂, hN₂⟩ := sosCanonicalCoefficients_parts_eq_selected K hK β
  refine ⟨max N₁ N₂, ?_⟩
  intro n Θ₁ Θ₂ hn hs B root s
  let r := sosCanonicalSelectedCoefficientReference B
  have hparts P hc := hN₂ n Θ₁ Θ₂ ((le_max_right N₁ N₂).trans hn) hs B P hc
  have hsource := hm n Θ₁ Θ₂ sosCanonicalMarkedReferences root s
    (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
    (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)
    (hN₁ n Θ₁ Θ₂ ((le_max_left N₁ N₂).trans hn)).2.2
  rw [show ((1/4:ℝ)/4) = 1/16 by norm_num] at hsource
  refine ⟨hrec K hK n Θ₁ Θ₂ B, hsource ?_⟩
  exact planarHistory_markedInput_of_parts K hK B (hb.2 n Θ₁ Θ₂ r) hparts

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalMarkedEnvelopes

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_markedPattern_connected`

```lean
theorem planarHistory_markedPattern_connected {n Θ₁ Θ₂ : ℕ+}
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 {P: Finset (PeriodicTile n Θ₁ Θ₂)} (hP: P ∈ periodicMarkedPatterns ρ):
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_markedInput_of_parts`

```lean
theorem planarHistory_markedInput_of_parts {n Θ₁ Θ₂ : ℕ+} {β C: ℝ}
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (hb: ∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 (sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P).1 ≤
 ENNReal.ofReal (Real.exp (-(1/4:ℝ)*β^(2/5:ℝ)*P.card)) ∧
 (sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P).2 ≤
 ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*P.card)) ∧
 ((sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P).2 ≠ 0 →
 periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂))
 (he: ∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 ((honeycombTorus n Θ₁ Θ₂).induce
 (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 (sosCanonicalCoefficients K hK B P).2 =
 sosSelectedPeriodicParts (sosCanonicalSelectedCoefficientReference B P) P):
 ArbitraryMarkedInput sosMarkedWitnessConstant β ((1/4:ℝ)*β^(2/5:ℝ))
 (C*Real.exp (-β/64)) sosCanonicalMarkedReferences
 (fun P => ((sosCanonicalCoefficients K hK B P).2.1).toNNReal)
 (fun P => ((sosCanonicalCoefficients K hK B P).2.2).toNNReal)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `sosMarkedInput_canonicalPartialEnvelopes`

```lean
theorem sosMarkedInput_canonicalPartialEnvelopes:
 ∃ (c: ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ),
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 (((sosCanonicalCoefficients K hK B P).2.1).toNNReal: ENNReal) = (sosCanonicalCoefficients K hK B P).2.1 ∧
 (((sosCanonicalCoefficients K hK B P).2.2).toNNReal: ENNReal) = (sosCanonicalCoefficients K hK B P).2.2) ∧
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
