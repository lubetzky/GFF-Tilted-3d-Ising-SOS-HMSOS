-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMarkedInputFamily
public import TiltedIsing.Impl.RG.MarkedWitnessEntropy
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentationFatness

/-!
# Geometric and counting properties of the SOS marked family

§4 [`sec:model-grassmann`]. The family-member fatness and rooted entropy follow
from its six-class presentations and the periodic-union count. The
fat-coefficient containment is kept conditional on the six-class
presentation extracted from `prop:sos-mixed-envelopes`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open Filter Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-! A `#fat-geometry-and-entropy` contribution is used here only through
its six-class presentation: a rooted presentation with the source
remainder and exceptional-orientation budgets. -/

/-- Every member of the SOS marked family is `(εβ,Rβ/2)`-fat, with the
explicit error supplied by its source six-class presentation
(§4 [`sec:model-grassmann`]). -/
theorem sosMarkedWitnessFamily_member_fatness
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (hβ : 0 ≤ β) (hR : 2 ≤ historyRadius β)
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hr : 0 < historyRadius β / 2,
      IsFatTorusPattern n Θ₁ Θ₂ (W : Set _)
        ⟨ε, hε⟩ ⟨historyRadius β / 2, hr⟩ := by
  obtain ⟨_, root, p, hp⟩ := hW
  have hδ : 0 ≤ sosMarkedWitnessConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) := by
    apply mul_nonneg sosMarkedWitnessConstant_properties.1.le
    apply add_nonneg
    · exact Real.rpow_nonneg hβ _
    · unfold historyLength historyBudget
      positivity
  let ε := 70 / historyRadius β +
    32 * (sosMarkedWitnessConstant *
      (historyThinThreshold β + historyLength β / historyBudget β))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hr : 0 < historyRadius β / 2 := by linarith
  refine ⟨ε, hε, hr, ?_⟩
  simpa only [ε, hp] using p.isFatTorus hR hδ

/-- The rooted entropy rate of the duplicate-free SOS six-class family
tends to zero, uniformly on the sufficiently large tori of the source
(§4 [`sec:model-grassmann`]). -/
theorem sosMarkedWitnessFamily_uniformEntropy :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      Tendsto (markedWitnessUniformRate C c sosMarkedWitnessConstant)
        atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        historyBudget β ≤ (s : ℝ) →
        Finite (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂
          s root) ∧
        (Nat.card (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂
          s root) : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c sosMarkedWitnessConstant β *
            (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, hfamily⟩ := rootedMarkedWitnesses_uniformEntropy
  obtain ⟨hrate, hcount⟩ := hfamily sosMarkedWitnessConstant
    sosMarkedWitnessConstant_properties.1.le
  exact ⟨C, c, hC, hc, hrate, hcount⟩

/-- The fat-pattern presentation clause needed from
`prop:sos-mixed-envelopes#fat-geometry-and-entropy` implies membership
in the fixed SOS marked family. This helper does not assert that the
mixed-envelope clause has been proved
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; §4 [`sec:model-grassmann`]). -/
theorem sosMarkedFatPattern_mem_family_of_sosMixedEnvelopes
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (hβ : 0 ≤ β)
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hsize : historyBudget β ≤ W.card)
    (hfatPresentation :
      ∃ root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
          (historyThinThreshold β +
            sosWitnessTorusRadiusConstant * historyLength β / historyBudget β)
          (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 /
            historyLength β) W.card root,
          p.tiles = W) :
    W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂ := by
  obtain ⟨root, p, hp⟩ := hfatPresentation
  have hmem := mem_markedWitnessFamily_of_fatPresentation
    (C := sosWitnessTorusRadiusConstant) hsize hβ p hp
  have hC : max sosWitnessTorusRadiusConstant 1 ≤ sosMarkedWitnessConstant := by
    unfold sosMarkedWitnessConstant
    nlinarith [le_max_left sosWitnessTorusRadiusConstant 1,
      le_max_right sosWitnessTorusRadiusConstant 1]
  change W ∈ markedWitnessFamily sosMarkedWitnessConstant β n Θ₁ Θ₂
  exact markedWitnessFamily_mono hC hβ hmem

/-!
## Statements

### `sosMarkedWitnessFamily_member_fatness`

Lean statement, verbatim:

```lean
theorem sosMarkedWitnessFamily_member_fatness
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (hβ : 0 ≤ β) (hR : 2 ≤ historyRadius β)
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ hr : 0 < historyRadius β / 2,
      IsFatTorusPattern n Θ₁ Θ₂ (W : Set _)
        ⟨ε, hε⟩ ⟨historyRadius β / 2, hr⟩
```

* The fixed SOS inverse temperature and torus are `β,n,Θ₁,Θ₂`.
* The source family member is `hW`; its minimum size and six-class
  presentation are unfolded from `sosMarkedWitnessFamily`.
* The torus fatness radius is `historyRadius β / 2` in the final subtype.
* The vanishing fatness error is represented explicitly by
  `70/R + 32 C_*(δᵍβ+L/B)`.
* This proves the member-fatness clause only; it does not prove that all
  nonzero SOS fat coefficients belong to the family.

### `sosMarkedWitnessFamily_uniformEntropy`

Lean statement, verbatim:

```lean
theorem sosMarkedWitnessFamily_uniformEntropy :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      Tendsto (markedWitnessUniformRate C c sosMarkedWitnessConstant)
        atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        historyBudget β ≤ (s : ℝ) →
        Finite (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂
          s root) ∧
        (Nat.card (rootedMarkedWitnesses sosMarkedWitnessConstant β n Θ₁ Θ₂
          s root) : ℝ) ≤
          Real.exp (markedWitnessUniformRate C c sosMarkedWitnessConstant β *
            (s : ℝ))
```

* The family constant is fixed before `β` and all torus/root/size data.
* The entropy rate tends to zero as `β→∞`.
* The finite-torus correction is absorbed under the stated
  `historyRadius β ≤ c * flatTorusSystole` condition.
* The size lower bound is exactly `Bβ ≤ s`.

### `sosMarkedFatPattern_mem_family_of_sosMixedEnvelopes`

Lean statement, verbatim:

```lean
theorem sosMarkedFatPattern_mem_family_of_sosMixedEnvelopes
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (hβ : 0 ≤ β)
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hsize : historyBudget β ≤ W.card)
    (hfatPresentation :
      ∃ root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
          (historyThinThreshold β +
            sosWitnessTorusRadiusConstant * historyLength β / historyBudget β)
          (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 /
            historyLength β) W.card root,
          p.tiles = W) :
    W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂
```

* `hfatPresentation` is the six-class presentation extracted by the
  `#fat-geometry-and-entropy` argument: its remainder is
  `δᵍβ + C L/B`, and its exceptional-orientation budget is `C R²/L`
  (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* The minimum size is the source fat-pattern lower bound, supplied as
  `hsize` (`the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]`).
* The result is actual pattern membership; roots and presentations are
  existential witnesses, not separate family members.
* This helper is conditional and is not a declaration of the source
  `family-properties` node. The exact SOS mixed-envelope clause that
  discharges `hfatPresentation` is not proved here.

-/

end TiltedIsing.Impl.Sos

end
