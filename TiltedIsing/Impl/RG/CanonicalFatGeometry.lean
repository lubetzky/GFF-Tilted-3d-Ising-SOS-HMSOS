-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPhysicalCoefficients

/-! # Fat geometry of every nonzero canonical fat coefficient

§4.1.1 [`sec:canonical-extension`]. The small branch projects its actual
planar ball core through an embedded chart. The large branch uses the
periodic mixed-envelope theorem on the very same torus pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalFatGeometryTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The planar and periodic branches have exactly the same minimum fat
size and geometric parameters, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCoefficients_fatGeometry_of_envelopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β c C D ε : ℝ) (C₀ : ℕ) (hR : 2 ≤ historyRadius β)
    (hε : 0 < ε) (hr : 0 < historyRadius β / 2)
    (hp : MixedPlanarConclusions β c C C₀ ε hR hε hr)
    (ht : MixedTorusConclusions β c C D C₀ ε hR hε hr)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hf : (canonicalCoefficients K hK β hR P).2.2 ≠ 0) :
    historyBudget β ≤ P.card ∧
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
        ⟨ε,hε⟩ ⟨historyRadius β / 2,hr⟩ := by
  by_cases hs : IsSmallCanonicalPattern K hK P
  · by_cases he : Nonempty (CanonicalPlanarExtension P)
    · let E := Classical.choice he
      have hcoeff := canonicalCoefficients_small_eq K hK hn β hR P hs E
      have hfat : mixedFatCoefficient E.reference β hR E.pattern ≠ 0 := by
        simpa only [hcoeff,CanonicalPlanarExtension.coefficients] using hf
      obtain ⟨hsize,hgeom⟩ := (hp.1 E.reference E.pattern E.in_reference).2.2.2 hfat
      exact ⟨by simpa only [E.card] using hsize,E.isFatTorus K hK hn hs hgeom⟩
    · exact False.elim (hf (by rw [canonicalCoefficients_small_unextendable K hK β hR P hs he]))
  · by_cases he : PeriodicPatternExtendable P
    · let φ := Classical.choose he
      have hcoeff := canonicalCoefficients_large K hK β hR P hs φ (Classical.choose_spec he) hc
      have hfat : periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
          (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≠ 0 := by
        simpa only [hcoeff,canonicalPeriodicParts,periodicHmsosFatCoefficient] using hf
      exact (ht.1 n Θ₁ Θ₂ φ P).2.2.2 hc hfat
    · exact False.elim (hf (by rw [canonicalCoefficients_large_unextendable K hK β hR P hs he]))

/-- Fat geometry in the canonical-completion proposition, uniformly over
all connected torus patterns, including patterns absent from the physical
sector, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCompletion_fatGeometry :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ (hR : 2 ≤ historyRadius β)
        (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        ∀ (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
        ∀ (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce
          (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        (canonicalCoefficients K hK β hR P).2.2 ≠ 0 →
        historyBudget β ≤ P.card ∧
          IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
            ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩ := by
  obtain ⟨c,C,D,C₀,ε,_,_,_,_,hlim,he⟩ := mixedEnvelopes
  refine ⟨ε,hlim,?_⟩
  intro K hK
  filter_upwards [he] with β hβ
  obtain ⟨hR,hε,hr,hp,ht⟩ := hβ
  exact ⟨hR,hε,hr,fun _ _ _ hn P hc hf =>
    canonicalCoefficients_fatGeometry_of_envelopes K hK β c C D (ε β) C₀ hR hε hr hp ht hn P hc hf⟩

end
end TiltedIsing.Impl.RG

/-!
## `canonicalCompletion_fatGeometry`

```lean
theorem canonicalCompletion_fatGeometry :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop, ∃ (hR : 2 ≤ historyRadius β)
        (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        ∀ (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
        ∀ (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        ((honeycombTorus n Θ₁ Θ₂).induce
          (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
        (canonicalCoefficients K hK β hR P).2.2 ≠ 0 →
        historyBudget β ≤ P.card ∧
          IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
            ⟨ε β,hε⟩ ⟨historyRadius β / 2,hr⟩
```

* §4.1.1 [`sec:canonical-extension`]: `canonicalCompletion_fatGeometry` quantifies over every connected torus pattern with a nonzero canonical fat coefficient.
* Temperature and volume conventions: the eventual β quantifier and `1000 ≤ n`; the rate is chosen before all slope sets, periods and patterns.
* The same minimum size is `historyBudget β ≤ P.card`.
* The same error and radius are literally `⟨ε β,hε⟩` and `⟨historyRadius β / 2,hr⟩` in `IsFatTorusPattern` on the entire covered region.
* `Tendsto ε atTop (𝓝 0)` states the required vanishing error.
* Small patterns need no compatible physical-sector reference: their chosen planar lift is measurable and injectively projects on its entire closed region; sorting is an area-preserving Euclidean isometry.
* Large patterns use the unconditional periodic envelope. The two zero branches cannot contribute.
-/
