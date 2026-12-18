-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialArbitraryCount

/-! # Absolute merged envelopes on all connected partial matchings

Lemma 4.12 [`lem:marked-union-envelopes`]; the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Numerical
bounds are reused unchanged; the geometry and counts use the full partial
matching carrier in both physical and arbitrary-envelope clauses.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance partialEnvelopeTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- All source physical conclusions with the complete partial output carrier. -/
def PeriodicMarkedPartialEnvelopeConclusion {n Θ₁ Θ₂ : ℕ+} (K β c ε : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (s : ℕ) : Prop :=
  (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
    periodicMarkedCoefficient K β ρ hR root s U =
      periodicMarkedThinCoefficient K β ρ hR root s U + periodicMarkedFatCoefficient K β ρ hR root s U ∧
    0 ≤ periodicMarkedThinCoefficient K β ρ hR root s U ∧
    0 ≤ periodicMarkedFatCoefficient K β ρ hR root s U ∧
    periodicMarkedThinCoefficient K β ρ hR root s U ≤ Real.exp (-c * β ^ (3 / 10 : ℝ) * U.card) ∧
    periodicMarkedFatCoefficient K β ρ hR root s U ≤ Real.exp (ε * U.card) ∧
    ((root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
      (U.card : ℝ) < max (s : ℝ) (historyBudget β)) →
      periodicMarkedThinCoefficient K β ρ hR root s U = 0 ∧
      periodicMarkedFatCoefficient K β ρ hR root s U = 0)) ∧
  (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
    (periodicMarkedThinCoefficient K β ρ hR root s) root m) ≤ 729 ^ m) ∧
  (∀ m : ℕ+, Finite (rootedPartialMarkedFatSupports K β ρ hR root s m) ∧
    (Nat.card (rootedPartialMarkedFatSupports K β ρ hR root s m) : ℝ) ≤ Real.exp (ε * (m : ℝ))) ∧
  (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
    periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
    ∃ (hε : 0 < ε) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
        ⟨ε,hε⟩ ⟨historyRadius β / 2,hr⟩)

/-- Physical numerical bounds, count and fatness on every connected partial matching. -/
theorem markedUnionEnvelopes_physicalPartialMatching (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
      PeriodicMarkedPartialEnvelopeConclusion K β c (ε β) ρ hR root s := by
  obtain ⟨c,η₁,e,hc,hη₁,he,hn⟩ := markedUnionEnvelopes_numericalBounds K hK
  obtain ⟨η₂,g,hη₂,hg,hgeom⟩ := markedUnionEnvelopes_partialMatchingSupportCount K hK
  let ε := fun β => |e β| + |g β|
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero,add_zero] using he.abs.add hg.abs
  refine ⟨c,min η₁ η₂,ε,hc,lt_min hη₁ hη₂,hε,?_⟩
  filter_upwards [hn,hgeom] with β hn hgeom
  obtain ⟨hR,hn⟩ := hn
  obtain ⟨_,hgeom⟩ := hgeom
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s hsys
  have hs₁ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_left η₁ η₂)
    (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hs₂ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_right η₁ η₂)
    (flatTorusSystole_pos n Θ₁ Θ₂).le)
  obtain ⟨hcount,hthin,hfat⟩ := hgeom n Θ₁ Θ₂ ρ root s hs₂
  have heε : e β ≤ ε β := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hgε : g β ≤ ε β := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨?_,hthin,?_,?_⟩
  · intro U hU
    obtain ⟨hs,ht0,hf0,ht,hf,hvan⟩ := hn n Θ₁ Θ₂ ρ root s U hU hs₁
    exact ⟨hs,ht0,hf0,ht,hf.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right heε (Nat.cast_nonneg _))),hvan⟩
  · intro m
    obtain ⟨hfin,hc⟩ := hcount m
    exact ⟨hfin,hc.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hgε (Nat.cast_nonneg _)))⟩
  · intro U hblack hmatch hconn hne
    obtain ⟨he,hr,hfat⟩ := hfat U hblack hmatch hconn hne
    exact ⟨he.trans_le hgε,hr,markedIsFatTorus_mono hfat hgε⟩

/-- All arbitrary-envelope conclusions on the complete partial output carrier. -/
def ArbitraryMarkedPartialEnvelopeConclusion {n Θ₁ Θ₂ : ℕ+} (K β c ε : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : Prop :=
  (∀ U, PeriodicBlackAnchored U → ArbitraryMarkedNumericalConclusion K β c ε ρ root s U ct cf) ∧
  (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
    (fun U => arbitraryMarkedThinCoefficient K β ρ root s U ct cf) root m) ≤ 729^m) ∧
  (∀ m : ℕ+, Finite (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf) ∧
    (Nat.card (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf):ℝ) ≤ Real.exp (ε*(m:ℝ))) ∧
  (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0 →
    ∃ (he : 0 < ε) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _) ⟨ε,he⟩ ⟨historyRadius β/2,hr⟩)

/-- Numerical, count and fatness bounds for arbitrary envelopes on every
connected partial matching, with only the source input assumptions. -/
theorem markedUnionEnvelopes_arbitraryPartialMatching (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (e₀ : ℝ → ℝ) (he₀ : Tendsto e₀ atTop (𝓝 0)) :
    ∃ (η : ℝ) (ε : ℝ → ℝ), 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
      historyRadius β ≤ η*flatTorusSystole n Θ₁ Θ₂ →
      ArbitraryMarkedInput K β (c*β^(2/5:ℝ)) (e₀ β) ρ ct cf →
      ArbitraryMarkedPartialEnvelopeConclusion K β (c/4) (ε β) ρ root s ct cf := by
  obtain ⟨η₁,e,hη₁,he,hn⟩ := arbitraryMarked_numericalBounds K c hK hc e₀ he₀
  obtain ⟨C,hC,hg⟩ := markedUnionEnvelopes_arbitraryPartialMatchingSupportCount
  obtain ⟨g,hg,hgeom⟩ := hg K hK
  let ε := fun β => |e β|+|g β|
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero,add_zero] using he.abs.add hg.abs
  have hRlim : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  refine ⟨min η₁ 1,ε,lt_min hη₁ (by norm_num),hε,?_⟩
  filter_upwards [hn,hgeom,hRlim.eventually (eventually_ge_atTop 2)] with β hn hgeom hR
  intro n Θ₁ Θ₂ ρ root s ct cf hsys hin
  have hs₁ := hsys.trans (mul_le_mul_of_nonneg_right (min_le_left η₁ 1)
    (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hsnet : historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ := by
    have hh := hsys.trans (mul_le_mul_of_nonneg_right (min_le_right η₁ 1)
      (flatTorusSystole_pos n Θ₁ Θ₂).le)
    simpa only [one_mul] using hh
  obtain ⟨hcount,hthin,hfat⟩ := hgeom hR n Θ₁ Θ₂ ρ root s ct cf hin.fat_geometry hsnet
  have heε : e β ≤ ε β := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hgε : g β ≤ ε β := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨?_,hthin,?_,?_⟩
  · intro U hU
    obtain ⟨hs,ht0,hf0,ht,hf,hvan⟩ := hn n Θ₁ Θ₂ ρ root s U ct cf hU hs₁ hin
    exact ⟨hs,ht0,hf0,ht,hf.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right heε (Nat.cast_nonneg _))),hvan⟩
  · intro m
    obtain ⟨hfin,hb⟩ := hcount m
    exact ⟨hfin,hb.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hgε (Nat.cast_nonneg _)))⟩
  · intro U hblack hmatch hconn hne
    obtain ⟨he,hr,hf⟩ := hfat U hblack hmatch hconn hne
    exact ⟨he.trans_le hgε,hr,markedIsFatTorus_mono hf hgε⟩

/-- Lemma 4.12 [`lem:marked-union-envelopes`], with both rooted fat
counts and fatness quantified over the complete connected partial-matching
carrier. No extension of the merged output to a reference
tiling is a premise, in the physical or arbitrary-envelope clause. -/
theorem markedUnionEnvelopes_withPartialMatchings :
    (∀ K : ℝ, 0 ≤ K →
      ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
        historyRadius β ≤ η*flatTorusSystole n Θ₁ Θ₂ →
        PeriodicMarkedPartialEnvelopeConclusion K β c (ε β) ρ hR root s) ∧
    (∀ K c : ℝ, 0 ≤ K → 0 < c →
      ∀ e₀ : ℝ → ℝ, Tendsto e₀ atTop (𝓝 0) →
      ∃ (η : ℝ) (ε : ℝ → ℝ), 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
          (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
        historyRadius β ≤ η*flatTorusSystole n Θ₁ Θ₂ →
        ArbitraryMarkedInput K β (c*β^(2/5:ℝ)) (e₀ β) ρ ct cf →
        ArbitraryMarkedPartialEnvelopeConclusion K β (c/4) (ε β) ρ root s ct cf) :=
  ⟨markedUnionEnvelopes_physicalPartialMatching,markedUnionEnvelopes_arbitraryPartialMatching⟩

end
end TiltedIsing.Impl.RG

/-!
## `lem:marked-union-envelopes` carrier

```lean
theorem markedUnionEnvelopes_withPartialMatchings :
    (∀ K : ℝ, 0 ≤ K →
      ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
        historyRadius β ≤ η*flatTorusSystole n Θ₁ Θ₂ →
        PeriodicMarkedPartialEnvelopeConclusion K β c (ε β) ρ hR root s) ∧
    (∀ K c : ℝ, 0 ≤ K → 0 < c →
      ∀ e₀ : ℝ → ℝ, Tendsto e₀ atTop (𝓝 0) →
      ∃ (η : ℝ) (ε : ℝ → ℝ), 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
          (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
          (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
          (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal),
        historyRadius β ≤ η*flatTorusSystole n Θ₁ Θ₂ →
        ArbitraryMarkedInput K β (c*β^(2/5:ℝ)) (e₀ β) ρ ct cf →
        ArbitraryMarkedPartialEnvelopeConclusion K β (c/4) (ε β) ρ root s ct cf)
```

The two conclusion predicates expand verbatim as follows.

```lean
def PeriodicMarkedPartialEnvelopeConclusion {n Θ₁ Θ₂ : ℕ+} (K β c ε : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (s : ℕ) : Prop :=
  (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
    periodicMarkedCoefficient K β ρ hR root s U =
      periodicMarkedThinCoefficient K β ρ hR root s U + periodicMarkedFatCoefficient K β ρ hR root s U ∧
    0 ≤ periodicMarkedThinCoefficient K β ρ hR root s U ∧
    0 ≤ periodicMarkedFatCoefficient K β ρ hR root s U ∧
    periodicMarkedThinCoefficient K β ρ hR root s U ≤ Real.exp (-c * β ^ (3 / 10 : ℝ) * U.card) ∧
    periodicMarkedFatCoefficient K β ρ hR root s U ≤ Real.exp (ε * U.card) ∧
    ((root ∉ periodicPatternSupport n Θ₁ Θ₂ U ∨
      (U.card : ℝ) < max (s : ℝ) (historyBudget β)) →
      periodicMarkedThinCoefficient K β ρ hR root s U = 0 ∧
      periodicMarkedFatCoefficient K β ρ hR root s U = 0)) ∧
  (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
    (periodicMarkedThinCoefficient K β ρ hR root s) root m) ≤ 729 ^ m) ∧
  (∀ m : ℕ+, Finite (rootedPartialMarkedFatSupports K β ρ hR root s m) ∧
    (Nat.card (rootedPartialMarkedFatSupports K β ρ hR root s m) : ℝ) ≤ Real.exp (ε * (m : ℝ))) ∧
  (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
    periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
    ∃ (hε : 0 < ε) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
        ⟨ε,hε⟩ ⟨historyRadius β / 2,hr⟩)

def ArbitraryMarkedPartialEnvelopeConclusion {n Θ₁ Θ₂ : ℕ+} (K β c ε : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : Prop :=
  (∀ U, PeriodicBlackAnchored U → ArbitraryMarkedNumericalConclusion K β c ε ρ root s U ct cf) ∧
  (∀ m : ℕ, Nat.card (rootedPeriodicMarkedSupports
    (fun U => arbitraryMarkedThinCoefficient K β ρ root s U ct cf) root m) ≤ 729^m) ∧
  (∀ m : ℕ+, Finite (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf) ∧
    (Nat.card (rootedPartialArbitraryMarkedFatSupports K β ρ root s m ct cf):ℝ) ≤ Real.exp (ε*(m:ℝ))) ∧
  (∀ U : Finset (PeriodicTile n Θ₁ Θ₂), PeriodicBlackAnchored U →
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≠ 0 →
    ∃ (he : 0 < ε) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _) ⟨ε,he⟩ ⟨historyRadius β/2,hr⟩)
```

* Lemma 4.12 [`lem:marked-union-envelopes`]: the physical coefficient, thin/fat allocations and
  nonnegativity are the first three numerical conjuncts in the physical
  conclusion, using the already defined actual insertion label sums.
* eq. (4.9) [`eq:marked-thin-envelope`]: the same numerical clause proves thin exponential
  decay and fat growth exp(ε_beta |U|); the overall ε tends to zero.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: unrestricted rooted thin count 729^m.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: finite rooted fat carrier with count
  exp(ε_beta m), counting every actual connected partial matching once.
  Its definition contains partial matching, size, root, connectedness and
  nonzero coefficient, and contains NO existential compatible reference.
* the proof of Lemma 4.12 [`lem:marked-union-envelopes`]: the final clause is universal over
  every connected black-anchored partial matching U with nonzero fat part,
  and proves fatness at error ε_beta and radius R_beta/2. It contains
  NO hypothesis of extendability of U to a reference tiling.
* Lemma 4.12 [`lem:marked-union-envelopes`]: both allocated coefficients vanish off the root and
  size condition |U| >= max(s,B_beta), in the numerical clauses.
* Lemma 4.12 [`lem:marked-union-envelopes`]: all torus carriers, net estimates and matching-cycle
  counts include noncontractible supports; no contractibility premise.
* Lemma 4.12 [`lem:marked-union-envelopes`]: the second conjunct treats arbitrary nonnegative
  envelopes with exactly ArbitraryMarkedInput, including absolute
  envelopes of signed coefficients. Its final output carrier has the
  same unrestricted partial-matching clauses as the physical one.
* Constant scope: K, c and the input vanishing rate precede the uniform
  output constants/rates; these precede β, periods, references of the
  constituent coefficients, root, size threshold and envelope functions.
* Volume regime: R_beta <= η times the flat-torus systole is the
  source's here-and-below sufficiently large n condition. Rates are
  uniform over all allowed physical periods and matching sectors.
* Proof ingredients, not source premises: different constituents may
  retain different reference tilings. Their occupied-cell and mixed-cell
  budgets add before references are forgotten; a reversible net/matching
  code counts the actual final pattern. The final support is never
  extended to a perfect matching.

-/
