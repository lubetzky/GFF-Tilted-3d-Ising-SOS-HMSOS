-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosEnlargedCoefficients
public import TiltedIsing.Impl.Sos.StackCoverExcess

import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

local instance sosMixedEnvelopesTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A history contributes to the enlarged coefficient of `P` exactly when its enlarged overlap
graph is connected and the union of its enlarged component patterns is `P`
(§3.2.5 [`sec:sos-mixed-coefficients`]). -/
def sosEnlargedSummandIncluded
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
    sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))

/-- The number of tiles in the base footprints of the history components classified as
high-excess at the source threshold `B = √β`
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosEnlargedHighExcessFootprintSize
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ℝ :=
  ∑ C : (Interface.historyOverlapGraph h).ConnectedComponent,
    if ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess h C then
      (sosStackCoverComponentPeriodicTiles h C).card
    else 0

/-- The source's `thin` classification of one summand: high-excess base footprints occupy at
least `d_β |P|` tiles (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def sosEnlargedSummandIsThin
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  historyThinThreshold β * (P.card : ℝ) ≤
    sosEnlargedHighExcessFootprintSize β h

/-- The source Boltzmann weight of one periodic two-step history
(§3.2.5 [`sec:sos-mixed-coefficients`]). -/
noncomputable def sosEnlargedCoefficientWeight
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-β * h.excess))

/-- The actual thin part of the enlarged-history coefficient, obtained by restricting its
history sum to summands whose high-excess footprints meet the source threshold
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosEnlargedThinCoefficient
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
    if sosEnlargedSummandIncluded S h P ∧ sosEnlargedSummandIsThin β h P then
      sosEnlargedCoefficientWeight β h else 0

/-- The actual fat part of the enlarged-history coefficient, consisting of the complementary
summands (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosEnlargedFatCoefficient
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
    if sosEnlargedSummandIncluded S h P ∧ ¬ sosEnlargedSummandIsThin β h P then
      sosEnlargedCoefficientWeight β h else 0

/-- The enlarged coefficient splits exactly into the source's nonnegative thin and fat
history sums. This is the algebraic split clause of `prop:sos-mixed-envelopes`
(Proposition 3.22 [`prop:sos-mixed-envelopes`]); it does not assert either numerical envelope. -/
theorem sosEnlargedCoefficient_eq_thin_add_fat
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P +
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P := by
  classical
  unfold sosEnlargedCoefficients sosEnlargedThinCoefficient sosEnlargedFatCoefficient
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro h
  by_cases hIncluded :
      SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
        sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))
  · by_cases hThin : sosEnlargedSummandIsThin β h P
    · change historyThinThreshold β * (P.card : ℝ) ≤
        sosEnlargedHighExcessFootprintSize β h at hThin
      simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
        sosEnlargedCoefficientWeight, hIncluded, hThin]
    · change ¬ (historyThinThreshold β * (P.card : ℝ) ≤
        sosEnlargedHighExcessFootprintSize β h) at hThin
      simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
        sosEnlargedCoefficientWeight, hIncluded, hThin]
  · simp [sosEnlargedSummandIncluded, sosEnlargedSummandIsThin,
      hIncluded]

/-!
## `sosEnlargedCoefficient_eq_thin_add_fat`

Lean statement, verbatim:

```lean
theorem sosEnlargedCoefficient_eq_thin_add_fat
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P +
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P
```

* Fixed source hypotheses: `S` contains the positive inverse temperature and history scales;
  `φ` is the monotone periodic reference (§3.2.5 [`sec:sos-mixed-coefficients`]).
* Pattern quantifier: `P` is an arbitrary finite pattern in the fixed periodic lozenge carrier
  (§3.2.5 [`sec:sos-mixed-coefficients`]).
* Conclusion clause: the enlarged coefficient is the sum of the nonnegative history sums
  restricted to the source's `thin` and complementary `fat` classification (Proposition 3.22 [`prop:sos-mixed-envelopes`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* This helper proves only the exact summand split. It is not one of the four graph step nodes and
  does not establish the thin/fat coefficient bounds, locality, rooted counts, or fat geometry.

-/

end

end TiltedIsing.Impl.Sos

end
