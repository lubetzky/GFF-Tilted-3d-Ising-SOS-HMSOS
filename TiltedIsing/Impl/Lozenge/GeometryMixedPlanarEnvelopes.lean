-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedFatGeometry
public import TiltedIsing.Impl.Lozenge.GeometryMixedThinCount
public import TiltedIsing.Impl.Lozenge.GeometryMixedThinNumerics

/-! # Assembled planar mixed envelopes

The planar clause of Proposition 3.12 [`prop:mixed-envelopes`]. The separate quotient clause
requires the actual periodic activities, not arbitrary assigned weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Sos
noncomputable section

/-- All planar conclusions of the mixed-envelope proposition for the
actual HMSOS coefficient, Proposition 3.12 [`prop:mixed-envelopes`]. The torus clause is separate. -/
theorem mixedEnvelopes_plane :
    ∃ (c C : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        (P : Set _) ⊆ φ.tiling →
        mixedCoefficient φ β hR P = mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P ∧
        mixedThinCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
        mixedFatCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
        (mixedFatCoefficient φ β hR P ≠ 0 → historyBudget β ≤ P.card ∧
          IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩)) ∧
      (∀ (root : HexVertex) (s : ℕ),
        (rootedMixedThinPatterns β hR root s).Finite ∧
        (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root s).Finite ∧
        ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤ Real.exp (ε β * s) := by
  obtain ⟨c,βt,hc,ht⟩ := mixedEnvelopes_thinEstimate
  obtain ⟨C,βf,hC,hf⟩ := mixedEnvelopes_fatBound
  obtain ⟨C₀,hC₀,hthin⟩ := mixedEnvelopes_thinCount
  obtain ⟨ε,hεlim,hfat⟩ := mixedEnvelopes_fatGeometryEntropy
  refine ⟨c,C,C₀,ε,hc,hC,hC₀,hεlim,?_⟩
  filter_upwards [hfat,eventually_ge_atTop βt,eventually_ge_atTop βf] with β hβ hβt hβf
  obtain ⟨hR,hε,hr,hgeom,hcount⟩ := hβ
  refine ⟨hR,hε,hr,?_,fun root s => hthin β hR root s,hcount⟩
  intro φ P hP
  exact ⟨planarMixedSummandSplit φ β hR P,ht β hβt φ hR P hP,
    hf β hβf φ hR P hP,hgeom φ P⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## Planar clause of `prop:mixed-envelopes`

```lean
theorem mixedEnvelopes_plane :
    ∃ (c C : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        (P : Set _) ⊆ φ.tiling →
        mixedCoefficient φ β hR P = mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P ∧
        mixedThinCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
        mixedFatCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
        (mixedFatCoefficient φ β hR P ≠ 0 → historyBudget β ≤ P.card ∧
          IsFat (coveredRegion (P : Set _)) ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩)) ∧
      (∀ (root : HexVertex) (s : ℕ),
        (rootedMixedThinPatterns β hR root s).Finite ∧
        (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root s).Finite ∧
        ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤ Real.exp (ε β * s)
```

* Absolute c, C, C₀ and the β-only rate are selected by the outer existential quantifiers.
* The sufficiently large temperature regime is `∀ᶠ β in atTop`; all scale and positivity witnesses are produced.
* The reference and each finite pattern in its tiling are universally quantified; the estimates hold even without a connectedness premise.
* The first conjunction gives the exact coefficient split, the thin bound, the fat bound, and fat minimum size and geometry.
* The last two clauses give finite rooted thin and fat families with bounds C₀^s and exp(εβ s).
* All activities and coefficient sums are the actual planar HMSOS definitions. The torus numerical clause is not included in this helper.
-/
