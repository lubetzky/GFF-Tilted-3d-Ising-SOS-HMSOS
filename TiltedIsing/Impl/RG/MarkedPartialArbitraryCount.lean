-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialArbitraryGeometry

/-! # The arbitrary-envelope count on the complete partial-matching carrier

Lemma 4.12 [`lem:marked-union-envelopes`]; the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. This completes the same carrier
extension for the arbitrary nonnegative envelopes, including absolute
values of signed coefficients.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance arbitraryPartialCountTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance arbitraryPartialCountVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Actual connected partial output patterns for arbitrary fat envelopes.
All reference tilings belong to the constituent data and are not counted. -/
def rootedPartialArbitraryMarkedFatSupports {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s m : ℕ)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) :=
  {U : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored U ∧ U.card = m ∧
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ U ∧ arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0}

/-- Vanishing rooted count and fatness for arbitrary envelopes on every
connected partial matching. The source constituent geometry is the only
geometric envelope hypothesis. No containing reference for U is assumed. -/
theorem markedUnionEnvelopes_arbitraryPartialMatchingSupportCount :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hR : 2 ≤ historyRadius β) (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
      (∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂) →
      historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ →
      (∀ m : ℕ+, Finite (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf) ∧
        (Nat.card (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf) : ℝ) ≤
          Real.exp (ε β*(m : ℝ))) ∧
      (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
        (fun U => arbitraryMarkedThinCoefficient K β ρ root s U ct cf) root m) ≤ 729^m) ∧
      (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
        TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
        arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0 →
        ∃ (he : 0 < ε β) (hr : 0 < historyRadius β/2),
          IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
            ⟨ε β,he⟩ ⟨historyRadius β/2,hr⟩) := by
  obtain ⟨C,hC,hcounts⟩ := partialMarkedUnionPatterns_uniformEntropy
  refine ⟨C,hC,?_⟩
  intro K hK
  obtain ⟨he,hcount⟩ := hcounts K hK
  let ε := fun β => partialMarkedUniformRate C K β + |markedMergedFatnessError K β|
  refine ⟨ε,?_,?_⟩
  · simpa only [abs_zero,add_zero] using he.add (markedMergedFatnessError_tendsto K).abs
  filter_upwards [hcount,eventually_ge_atTop (0 : ℝ)] with β hc hβ
  intro hR n Θ₁ Θ₂ ρ root s ct cf hcf hsys
  refine ⟨?_,fun m => rootedPeriodicMarkedSupports_count _ root m,?_⟩
  · intro m
    by_cases hsize : historyBudget β ≤ (m : ℝ)
    · obtain ⟨hfin,hb⟩ := hc n Θ₁ Θ₂ m root hsys hsize
      letI := hfin
      let f : rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf →
          partialMarkedUnionPatterns n Θ₁ Θ₂ (historyRadius β)
            (K*(historyThinThreshold β+historyLength β/historyBudget β))
            (K*historyRadius β^2/historyLength β) (historyThinThreshold β) 2 m root := fun U =>
        ⟨periodicTilePattern n Θ₁ Θ₂ U.val,
          (periodicTilePattern_card_black U.property.1).trans U.property.2.1,
          (arbitraryMarkedFatCoefficient_partialGeometry K β hK hβ hR ρ root s U.val ct cf
            hcf U.property.1 U.property.2.2.1 U.property.2.2.2.1 U.property.2.2.2.2.2).1⟩
      have hi : Function.Injective f := by
        intro U V he
        exact Subtype.ext (periodicTilePattern_injective_black U.property.1 V.property.1
          (congrArg Subtype.val he))
      refine ⟨Finite.of_injective f hi,?_⟩
      apply ((Nat.cast_le.mpr (Nat.card_le_card_of_injective f hi)).trans hb).trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right (abs_nonneg _)
    · haveI : IsEmpty (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf) := by
        refine ⟨fun U => ?_⟩
        have hsmall : (U.val.card : ℝ) < max (s : ℝ) (historyBudget β) := by
          rw [U.property.2.1]
          exact (lt_of_not_ge hsize).trans_le (le_max_right _ _)
        exact U.property.2.2.2.2.2 (arbitraryMarked_parts_vanish K β ρ root s U.val
          U.property.1 ct cf (Or.inr hsmall)).2
      exact ⟨inferInstance,by simp only [Nat.card_of_isEmpty,Nat.cast_zero]; positivity⟩
  · intro U hblack hmatch hconn hne
    obtain ⟨_,he,hr,hf⟩ := arbitraryMarkedFatCoefficient_partialGeometry K β hK hβ hR
      ρ root s U ct cf hcf hblack hmatch hconn hne
    have hle : markedMergedFatnessError K β ≤ ε β :=
      (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    exact ⟨he.trans_le hle,hr,markedIsFatTorus_mono hf hle⟩

end
end TiltedIsing.Impl.RG

/-!
## Unrestricted merged-fat support count and geometry

```lean
theorem markedUnionEnvelopes_arbitraryPartialMatchingSupportCount:
 ∃ C: ℝ, 1 ≤ C ∧ ∀ K: ℝ, 0 ≤ K →
 ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∀ (hR: 2 ≤ historyRadius β) (n Θ₁ Θ₂ : ℕ+)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (ct cf: Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
 (∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 →
 periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily K β n Θ₁ Θ₂) →
 historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ →
 (∀ m: ℕ+, Finite (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf) ∧
 (Nat.card (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf): ℝ) ≤
 Real.exp (ε β*(m: ℝ))) ∧
 (∀ m: ℕ, Nat.card (rootedPeriodicMarkedSupports
 (fun U => arbitraryMarkedThinCoefficient K β ρ root s U ct cf) root m) ≤ 729^m) ∧
 (∀ U: Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
 TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U: Set _)).Connected →
 arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0 →
 ∃ (he: 0 < ε β) (hr: 0 < historyRadius β/2),
 IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U: Set _)
 ⟨ε β,he⟩ ⟨historyRadius β/2,hr⟩)
```

* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: the actual nonzero merged-fat coefficient supplies a
 contributing label summand; no decomposition hypothesis is added.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: all constituent six-class presentations are extracted
 separately. The remainder is K(d_beta+L_beta/B_beta). Their total tile
 mass is bounded by 2|U|, and the thin-labelled remainder by d_beta|U|.
* Complete source carrier: black-anchored connected partial matchings;
 the root, actual tile size and nonzero coefficient occur in the counted
 subtype. No existential containing reference occurs in that subtype.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: each actual pattern injects into its exact seven-support
 net code plus matching fibers. The decoder forgets every presentation
 and reference, so none adds counting multiplicity.
* Constant scope: all rates and radius/systole constants precede beta,
 physical periods, references of constituents, roots and sizes.
* Vanishing entropy: Tendsto ε atTop (nhds 0); the rooted count is
 exp(ε_beta*m) for every positive size, including the empty-size-range
 case m<B_beta where the source coefficient vanishes.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: IsFatTorusPattern at error ε_beta and radius R_beta/2
 holds for every connected partial output matching with nonzero fat part.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: the unrestricted thin rooted count is 729^m.
* Noncontractible supports are included; the volume condition is the
 printed sufficiently-large-volume regime in radius/systole form.
* The arbitrary-envelope declaration, when used, assumes only the
 source geometry of its nonzero fat constituents. It does not assume
 geometry, a reference extension, or a count for its merged output.

-/
