-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityReferenceIndependent
public import TiltedIsing.Impl.RG.PeriodicLocalityHmsosActivity

/-! # Reference independence of the source periodic HMSOS coefficients

The first two assertions of Lemma 4.10 [`lem:periodic-locality`],
using the actual constrained activity from Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]. The full node
also requires the planar-agreement clause at Lemma 4.10 [`lem:periodic-locality`].
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The full periodic source coefficient, with the two transverse HMSOS
constraints retained in every actual configuration weight; §4.1.1 [`sec:canonical-extension`]. -/
def periodicHmsosCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β) B L R hR P

/-- The thin source coefficient, Lemma 4.10 [`lem:periodic-locality`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. -/
def periodicHmsosThinCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R d : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P

/-- The fat source coefficient, Lemma 4.10 [`lem:periodic-locality`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. -/
def periodicHmsosFatCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R d : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β) B L R d hR P

/-- The actual full, thin, and fat HMSOS coefficients depend only on their
connected torus pattern, with no large-n premise (Lemma 4.10 [`lem:periodic-locality`]).
This declaration proves those two assertions; it does not claim the
planar-comparison clause of the complete locality node. -/
theorem periodicLocality_hmsosReferenceIndependent {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    periodicHmsosCoefficient β φ B L R hR P = periodicHmsosCoefficient β ψ B L R hR P ∧
      periodicHmsosThinCoefficient β φ B L R d hR P =
        periodicHmsosThinCoefficient β ψ B L R d hR P ∧
      periodicHmsosFatCoefficient β φ B L R d hR P =
        periodicHmsosFatCoefficient β ψ B L R d hR P := by
  apply periodicLocality_coefficients_of_localActivity φ ψ
    (periodicHmsosDefectActivity φ β) (periodicHmsosDefectActivity ψ β) ?_
    B L R d hR P hPφ hPψ hconn
  intro K D hh
  exact periodicHmsosDefectActivity_eq_of_localHeight β φ ψ K D hh

end
end TiltedIsing.Impl.RG

/-!
## Periodic coefficient definition (§4.1.1 [`sec:canonical-extension`])

```lean
def periodicHmsosCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R: ℝ) (hR: 2 ≤ R)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)): ENNReal :=
 periodicMixedCoefficient φ (periodicHmsosDefectActivity φ β) B L R hR P
```

* Physical periods and compatible reference: the positive indices `n Θ₁ Θ₂` and `φ`.
* Inverse temperature and fixed geometric parameters: `β B L R hR`.
* Finite torus pattern: `P: Finset (PeriodicTile n Θ₁ Θ₂)`.
* Periodic mixed-family sum: `periodicMixedCoefficient` is the sum over
 connected compatible families whose enlarged-pattern union is P.
* Source activity: `periodicHmsosDefectActivity φ β`, retaining both transverse
 monotonicity tests, rather than the unrestricted quotient activity bound.
* The definition extends to all finite patterns; the occurrence and connectedness
 hypotheses are imposed in the locality theorem below.

## First two assertions of `lem:periodic-locality`

```lean
theorem periodicLocality_hmsosReferenceIndependent {n Θ₁ Θ₂ : ℕ+}
 (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
 (B L R d: ℝ) (hR: 2 ≤ R) (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (hPφ : (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
 (hPψ : (P: Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
 (hconn: ((honeycombTorus n Θ₁ Θ₂).induce
 (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected):
 periodicHmsosCoefficient β φ B L R hR P = periodicHmsosCoefficient β ψ B L R hR P ∧
 periodicHmsosThinCoefficient β φ B L R d hR P =
 periodicHmsosThinCoefficient β ψ B L R d hR P ∧
 periodicHmsosFatCoefficient β φ B L R d hR P =
 periodicHmsosFatCoefficient β ψ B L R d hR P
```

* Every pair h,h′ in the same prescribed-monodromy sector: `φ ψ` on the same indices.
* Connected torus pattern occurring in both: `P`, `hPφ`, `hPψ`, and `hconn`.
* Full periodic coefficients agree: the first equality.
* The thin parts agree separately: the second equality.
* The fat parts agree separately: the third equality.
* Fixed source witness parameters: `B L R d hR`; the result holds for every such
 choice, and hence for the source's history scales.
* : there is no large-n, nonwrapping, ball-embedding or weight-transport premise.
* This is PARTIAL coverage of the full node: the positive constant η_* and the
 planar-agreement clause at Lemma 4.10 [`lem:periodic-locality`] remain to be established.
-/

