-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialUniformEntropy

/-! # Full partial-matching geometry and rooted count of merged-fat supports

The proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The counted carrier has no
existential containing reference. All merged decompositions are forgotten.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance partialSupportCountTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance partialSupportCountVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Actual connected partial matchings with nonzero merged-fat coefficient.
There is no requirement that the whole pattern extend to a perfect tiling. -/
def rootedPartialMarkedFatSupports {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s m : ℕ) :=
  {U : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored U ∧ U.card = m ∧
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ U ∧
    periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0}

/-- The source fat rooted count and fatness on every connected partial
matching U, replacing the old containing-reference restriction. The thin
count is the unrestricted lattice-animal count on the same torus. -/
theorem markedUnionEnvelopes_partialMatchingSupportCount (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      historyRadius β ≤ c*flatTorusSystole n Θ₁ Θ₂ →
      (∀ m : ℕ+, Finite (rootedPartialMarkedFatSupports K β ρ hR root s m) ∧
        (Nat.card (rootedPartialMarkedFatSupports K β ρ hR root s m) : ℝ) ≤ Real.exp (ε β*(m : ℝ))) ∧
      (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
        (periodicMarkedThinCoefficient K β ρ hR root s) root m) ≤ 729^m) ∧
      (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
        TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
        ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
        periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
        ∃ (he : 0 < ε β) (hr : 0 < historyRadius β/2),
          IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
            ⟨ε β,he⟩ ⟨historyRadius β/2,hr⟩) := by
  obtain ⟨K',c₁,hK',hc₁,hdata⟩ := periodicMarkedFatCoefficient_partialData K hK
  obtain ⟨C,hC,hcounts⟩ := partialMarkedUnionPatterns_uniformEntropy
  obtain ⟨hcε,hcount⟩ := hcounts K' hK'
  obtain ⟨c₂,ε₂,hc₂,hε₂,hfat⟩ := periodicMarkedFatCoefficient_isFatTorus_partialMatching K hK
  let ε := fun β => partialMarkedUniformRate C K' β + |ε₂ β|
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero,add_zero] using hcε.add hε₂.abs
  refine ⟨min c₁ (min 1 c₂),ε,lt_min hc₁ (lt_min (by norm_num) hc₂),hε,?_⟩
  filter_upwards [hdata,hcount,hfat] with β hd hc hf
  obtain ⟨hR,hd⟩ := hd
  obtain ⟨_,hf⟩ := hf
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s hsys
  have hsystoleNonneg : 0 ≤ flatTorusSystole n Θ₁ Θ₂ := (flatTorusSystole_pos _ _ _).le
  have hs₁ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_left c₁ (min 1 c₂)) hsystoleNonneg)
  have hs₂ := hsys.trans (mul_le_mul_of_nonneg_right
    ((min_le_right c₁ (min 1 c₂)).trans (min_le_right 1 c₂)) hsystoleNonneg)
  have hsnet : historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ := by
    have hh := hsys.trans (mul_le_mul_of_nonneg_right
      ((min_le_right c₁ (min 1 c₂)).trans (min_le_left 1 c₂)) hsystoleNonneg)
    simpa only [one_mul] using hh
  refine ⟨?_,fun m => rootedPeriodicMarkedSupports_count _ root m,?_⟩
  · intro m
    by_cases hsize : historyBudget β ≤ (m : ℝ)
    · obtain ⟨hfin,hb⟩ := hc n Θ₁ Θ₂ m root hsnet hsize
      letI := hfin
      let f : rootedPartialMarkedFatSupports K β ρ hR root s m →
          partialMarkedUnionPatterns n Θ₁ Θ₂ (historyRadius β)
            (K'*(historyThinThreshold β+historyLength β/historyBudget β))
            (K'*historyRadius β^2/historyLength β) (historyThinThreshold β) 2 m root := fun U =>
        ⟨periodicTilePattern n Θ₁ Θ₂ U.val,
          (periodicTilePattern_card_black U.property.1).trans U.property.2.1,
          hd n Θ₁ Θ₂ ρ root s U.val U.property.1 U.property.2.2.1 U.property.2.2.2.1
            hs₁ U.property.2.2.2.2.2⟩
      have hi : Function.Injective f := by
        intro U V he
        exact Subtype.ext (periodicTilePattern_injective_black U.property.1 V.property.1
          (congrArg Subtype.val he))
      refine ⟨Finite.of_injective f hi,?_⟩
      apply ((Nat.cast_le.mpr (Nat.card_le_card_of_injective f hi)).trans hb).trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right (abs_nonneg _)
    · haveI : IsEmpty (rootedPartialMarkedFatSupports K β ρ hR root s m) := by
        refine ⟨fun U => ?_⟩
        have hsmall : (U.val.card : ℝ) < max (s : ℝ) (historyBudget β) := by
          rw [U.property.2.1]
          exact (lt_of_not_ge hsize).trans_le (le_max_right _ _)
        exact U.property.2.2.2.2.2 (periodicMarked_parts_vanish K β ρ hR root s U.val
          U.property.1 (Or.inr hsmall)).2
      exact ⟨inferInstance,by simp only [Nat.card_of_isEmpty,Nat.cast_zero]; positivity⟩
  · intro U hblack hmatch hconn hne
    obtain ⟨he,hr,hf⟩ := hf n Θ₁ Θ₂ ρ root s U hblack hmatch hs₂ hne
    have hrate : 0 ≤ partialMarkedUniformRate C K' β := abs_nonneg _
    have hle : ε₂ β ≤ ε β := (le_abs_self _).trans (le_add_of_nonneg_left hrate)
    exact ⟨he.trans_le hle,hr,markedIsFatTorus_mono hf hle⟩

end
end TiltedIsing.Impl.RG

/-!
## Unrestricted merged-fat support count and geometry

```lean
theorem markedUnionEnvelopes_partialMatchingSupportCount (K: ℝ) (hK: 0 ≤ K):
 ∃ (c: ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ),
 historyRadius β ≤ c*flatTorusSystole n Θ₁ Θ₂ →
 (∀ m: ℕ+, Finite (rootedPartialMarkedFatSupports K β ρ hR root s m) ∧
 (Nat.card (rootedPartialMarkedFatSupports K β ρ hR root s m): ℝ) ≤ Real.exp (ε β*(m: ℝ))) ∧
 (∀ m: ℕ, Nat.card (rootedPeriodicMarkedSupports
 (periodicMarkedThinCoefficient K β ρ hR root s) root m) ≤ 729^m) ∧
 (∀ U: Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
 TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U: Set _)).Connected →
 periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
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
