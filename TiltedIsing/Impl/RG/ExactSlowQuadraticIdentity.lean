-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PhysicalDispersion

import Mathlib.Tactic

/-!
# Exact slow quadratic identity

The chartwise identity in the proof of Lemma 5.27 [`lem:moving-first-integration`], follows from the definition
of the physical dressed dispersion. The local chart condition records the centered representative
at the selected Fermi point and the vanishing of the other chart summand.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### Eq. (5.25) [`eq:exact-slow-quadratic-identity`] -/

/-- The real momentum coordinate of the `ω` Fermi point. -/
noncomputable def physicalDispersionPointCoordinates (P : PhysicalDispersionSetup)
    (ω : Fin 2) : ℝ × ℝ :=
  (Complex.re (physicalDispersionPoint P ω), Complex.im (physicalDispersionPoint P ω))

/-- The index of the other Fermi chart. -/
def physicalDispersionOppositeIndex (ω : Fin 2) : Fin 2 :=
  if ω = 0 then 1 else 0

/-- The jet attached to one of the two physical charts. -/
def physicalDispersionChartJet (P : PhysicalDispersionSetup) (ω : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  if ω = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q

/-- Membership in the local `ω` chart: the centered torus representative at `p^ω` is `q`,
and the adapted cutoff of the opposite chart vanishes there (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
def physicalDispersionLocalChart (P : PhysicalDispersionSetup) (ω : Fin 2) :
    Set (ℝ × ℝ) :=
  {q | physicalTorusChartDifference
      (physicalDispersionPointCoordinates P ω + q)
      (physicalDispersionPointCoordinates P ω) = q ∧
    physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference
        (physicalDispersionPointCoordinates P ω + q)
        (physicalDispersionPointCoordinates P (physicalDispersionOppositeIndex ω))) = 0}

/-- On its local chart the physical dispersion has exactly the compensating jet factorization;
the factorization follows from the definition of `physicalDressedDispersion`
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem physicalDressedDispersion_chartFactorization (P : PhysicalDispersionSetup)
    (ω : Fin 2) (q : ℝ × ℝ) (hq : q ∈ physicalDispersionLocalChart P ω) :
    P.mu (physicalDispersionPointCoordinates P ω + q) -
        physicalDressedDispersion P (physicalDispersionPointCoordinates P ω + q) =
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionChartJet P ω q := by
  rcases hq with ⟨hsame, hother⟩
  fin_cases ω
  · change physicalTorusChartDifference
        (physicalDispersionPointCoordinates P 0 + q)
        (physicalDispersionPointCoordinates P 0) = q at hsame
    change physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference
          (physicalDispersionPointCoordinates P 0 + q)
          (physicalDispersionPointCoordinates P 1)) = 0 at hother
    unfold physicalDressedDispersion
    simp [physicalDispersionPointCoordinates, physicalDispersionPoint,
      physicalDispersionPlusPoint] at hsame hother ⊢
    rw [hsame, hother]
    simp [physicalDispersionChartJet]
  · change physicalTorusChartDifference
        (physicalDispersionPointCoordinates P 1 + q)
        (physicalDispersionPointCoordinates P 1) = q at hsame
    change physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference
          (physicalDispersionPointCoordinates P 1 + q)
          (physicalDispersionPointCoordinates P 0)) = 0 at hother
    unfold physicalDressedDispersion
    simp [physicalDispersionPointCoordinates, physicalDispersionPoint,
      physicalDispersionPlusPoint] at hsame hother ⊢
    rw [hsame, hother]
    simp [physicalDispersionChartJet]

/-- Exact slow quadratic-form identity on either physical Fermi chart
(eq. (5.25) [`eq:exact-slow-quadratic-identity`]). -/
theorem exactSlowQuadraticIdentity_sourceFormula (P : PhysicalDispersionSetup)
    (ω : Fin 2) (q : ℝ × ℝ) (hq : q ∈ physicalDispersionLocalChart P ω)
    (hχ : 0 < physicalDispersionAdaptedCutoff P q) :
    P.mu (physicalDispersionPointCoordinates P ω + q) /
        (physicalDispersionAdaptedCutoff P q : ℂ) =
      physicalDressedDispersion P (physicalDispersionPointCoordinates P ω + q) /
          (physicalDispersionAdaptedCutoff P q : ℂ) +
        physicalDispersionChartJet P ω q := by
  have hfactor := physicalDressedDispersion_chartFactorization P ω q hq
  have hnum : P.mu (physicalDispersionPointCoordinates P ω + q) =
      physicalDressedDispersion P (physicalDispersionPointCoordinates P ω + q) +
        (physicalDispersionAdaptedCutoff P q : ℂ) *
          physicalDispersionChartJet P ω q := by
    linear_combination hfactor
  rw [hnum]
  have hχne : (physicalDispersionAdaptedCutoff P q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hχ)
  field_simp [hχne]

end TiltedIsing.Impl.RG

/-!
## `eq:exact-slow-quadratic-identity`

Verbatim Lean declaration:

```lean
theorem exactSlowQuadraticIdentity_sourceFormula (P : PhysicalDispersionSetup)
    (ω : Fin 2) (q : ℝ × ℝ) (hq : q ∈ physicalDispersionLocalChart P ω)
    (hχ : 0 < physicalDispersionAdaptedCutoff P q) :
    P.mu (physicalDispersionPointCoordinates P ω + q) /
        (physicalDispersionAdaptedCutoff P q : ℂ) =
      physicalDressedDispersion P (physicalDispersionPointCoordinates P ω + q) /
          (physicalDispersionAdaptedCutoff P q : ℂ) +
        physicalDispersionChartJet P ω q
```

- Physical data and the definition of `D_y`: `P : PhysicalDispersionSetup`, whose field
  `physicalDressedDispersion` is the defined physical dispersion from `eq:physical-dispersion`.
- `ω∈{+,-}`: `ω : Fin 2`, indexing the paired plus and minus charts.
- `q` in that chart: `hq`, whose first condition selects the centered representative at `p^ω`
  and whose second condition says the other chart summand vanishes.
- `χ_y(q)>0`: `hχ`.
- The displayed exact quadratic-form identity: the theorem conclusion, with the same numerator,
  denominator and compensating jet.
- Source: the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

