-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedFatSupportNode

/-! # Assembling the physical marked envelopes

Lemma 4.12 [`lem:marked-union-envelopes`] combines numerical collection estimates and the
six-class geometry. This module assembles those clauses for the actual
periodic physical coefficients, uniformly over wrapping supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The physical conclusions of Lemma 4.12 [`lem:marked-union-envelopes`] for the defined absolute
marked insertion. All support counts count patterns, not summands. -/
def PeriodicMarkedEnvelopeConclusion {n Θ₁ Θ₂ : ℕ+} (K β c ε : ℝ)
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
  (∀ m : ℕ+, Finite (rootedPeriodicMarkedFatSupports K β ρ hR root s m) ∧
    (Nat.card (rootedPeriodicMarkedFatSupports K β ρ hR root s m) : ℝ) ≤ Real.exp (ε * (m : ℝ))) ∧
  (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset (PeriodicTile n Θ₁ Θ₂)),
    (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected →
    periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
    ∃ (hε : 0 < ε) (hr : 0 < historyRadius β / 2),
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ U : Set _)
        ⟨ε,hε⟩ ⟨historyRadius β / 2,hr⟩)

/-- All numerical, geometric, rooted-count and support-vanishing clauses
for the actual physical marked coefficients (Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedUnionEnvelopes_physical (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
      PeriodicMarkedEnvelopeConclusion K β c (ε β) ρ hR root s := by
  obtain ⟨c,η₁,e,hc,hη₁,he,hn⟩ := markedUnionEnvelopes_numericalBounds K hK
  obtain ⟨K',η₂,g,hK',hη₂,hg,hgeom⟩ := markedUnionEnvelopes_fatSupportCount K hK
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
  · intro φ U hU hconn hne
    obtain ⟨_,he,hr,hfat⟩ := hfat φ U hU hconn hne
    exact ⟨he.trans_le hgε,hr,markedIsFatTorus_mono hfat hgε⟩

end
end TiltedIsing.Impl.RG
end

/-!
## `markedUnionEnvelopes_physical`

```lean
theorem markedUnionEnvelopes_physical (K: ℝ) (hK: 0 ≤ K):
 ∃ (c η : ℝ) (ε : ℝ → ℝ), 0 < c ∧ 0 < η ∧ Tendsto ε atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ hR: 2 ≤ historyRadius β,
 ∀ (n Θ₁ Θ₂ : ℕ+)
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ),
 historyRadius β ≤ η * flatTorusSystole n Θ₁ Θ₂ →
 PeriodicMarkedEnvelopeConclusion K β c (ε β) ρ hR root s
```

* Physical coefficient hypothesis: periodicMarkedCoefficient is the defined absolute
 insertion of the actual HMSOS thin and fat coefficients, for arbitrary per-pattern references.
* Fixed witness parameter: K,hK.
* Uniform constants: c,η,ε are chosen before beta, period, reference choices, root and s.
* Vanishing common error: Tendsto ε atTop (𝓝 0).
* Source sufficiently-large-volume regime: Rβ ≤ η times systole.
* Split: first clause of PeriodicMarkedEnvelopeConclusion, with the defined labelled allocations.
* Nonnegativity: the next two clauses for each black-anchored physical U.
* Thin decay and fat growth: exp(-c β^(3/10)|U|) and exp(εβ|U|).
* Root and size restrictions: both parts vanish outside x∈S(U), |U|≥max(s,Bβ).
* Thin rooted count: ≤729^m on all connected physical partial matchings.
* Fat rooted count: ≤exp(εβ m) on all physical merged-fat supports; reference witnesses are not counted.
* Fat geometry: every nonzero fat output contained in a physical reference and connected
 is (εβ,Rβ/2)-fat; these are its source pattern-carrier conditions.
* Noncontractibility: there is no wrapping exclusion anywhere.
* Scope limitation: this declaration assembles the actual physical coefficient result.
 It does not assert the last source sentence for arbitrary nonnegative envelopes
 satisfying only coefficient bounds and six-class geometry, or absolute signed envelopes.
 Consequently the full source node Lemma 4.12 [`lem:marked-union-envelopes`] is not claimed here.
-/
