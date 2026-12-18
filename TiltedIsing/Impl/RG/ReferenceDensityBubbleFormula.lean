-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityBubble
import Mathlib.Tactic

/-!
# Explicit torus bubble multiplier

This file defines the multiplier, on the physical periodic torus carrier
`(2π/L)ℤ²`. The finite-cutoff convergence to this multiplier remains a separate analytic result.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- Physical momentum of a periodic torus mode, on the same carrier scale as the shells. -/
noncomputable def referenceDensityPeriodicMomentum (L : ℝ) (p : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi / L) • ((p.1 : ℝ), (p.2 : ℝ))

/-- Complex coordinate of the physical periodic torus momentum. -/
noncomputable def referenceDensityPeriodicComplexMomentum (L : ℝ) (p : ℤ × ℤ) : ℂ :=
  ((referenceDensityPeriodicMomentum L p).1 : ℂ) +
    Complex.I * ((referenceDensityPeriodicMomentum L p).2 : ℂ)

/-- The explicit bubble multiplier, in physical torus momentum units. -/
noncomputable def referenceDensityExplicitBubble (L : ℝ) (chirality : Bool)
    (p : ℤ × ℤ) : ℂ :=
  referenceDensityDiracDispersion (!chirality)
      (referenceDensityPeriodicComplexMomentum L p) /
    (((4 * Real.pi : ℝ) : ℂ) *
      referenceDensityDiracDispersion chirality
        (referenceDensityPeriodicComplexMomentum L p))

/-- The chiral Dirac dispersion has no zero at a nonzero periodic torus momentum. -/
theorem referenceDensityPeriodicDiracDispersion_ne_zero (L : ℝ) (hL : 0 < L)
    (chirality : Bool) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion chirality
      (referenceDensityPeriodicComplexMomentum L p) ≠ 0 := by
  intro hD
  have hfirst : (p.1 : ℝ) = 0 := by
    have hq : (referenceDensityPeriodicMomentum L p).1 = 0 := by
      have h := congrArg Complex.im hD
      cases chirality <;>
        simpa [referenceDensityDiracDispersion, referenceDensityPeriodicComplexMomentum] using h
    have hs : 2 * Real.pi / L ≠ 0 := ne_of_gt (div_pos (by positivity) hL)
    have hmul : (2 * Real.pi / L) * (p.1 : ℝ) = 0 := by
      simpa [referenceDensityPeriodicMomentum, Prod.smul_mk] using hq
    exact (mul_eq_zero.mp hmul).resolve_left hs
  have hsecond : (p.2 : ℝ) = 0 := by
    have hq : (referenceDensityPeriodicMomentum L p).2 = 0 := by
      have h := congrArg Complex.re hD
      cases chirality <;>
        simpa [referenceDensityDiracDispersion, referenceDensityPeriodicComplexMomentum] using h
    have hs : 2 * Real.pi / L ≠ 0 := ne_of_gt (div_pos (by positivity) hL)
    have hmul : (2 * Real.pi / L) * (p.2 : ℝ) = 0 := by
      simpa [referenceDensityPeriodicMomentum, Prod.smul_mk] using hq
    exact (mul_eq_zero.mp hmul).resolve_left hs
  have hpfirst : p.1 = 0 := by exact_mod_cast hfirst
  have hpsecond : p.2 = 0 := by exact_mod_cast hsecond
  exact hp (Prod.ext hpfirst hpsecond)

/-- The explicit bubble denominator is nonzero at every nonzero periodic torus momentum. -/
theorem referenceDensityExplicitBubble_denominator_ne_zero (L : ℝ) (hL : 0 < L)
    (chirality : Bool) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    (((4 * Real.pi : ℝ) : ℂ) *
      referenceDensityDiracDispersion chirality
        (referenceDensityPeriodicComplexMomentum L p)) ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (by positivity)
  · exact referenceDensityPeriodicDiracDispersion_ne_zero L hL chirality hp

/-- The explicit multiplier is the chirality ratio on the physical periodic carrier. -/
theorem referenceDensityExplicitBubble_eq_formula (L : ℝ) (chirality : Bool)
    (p : ℤ × ℤ) :
    referenceDensityExplicitBubble L chirality p =
      referenceDensityDiracDispersion (!chirality)
          (referenceDensityPeriodicComplexMomentum L p) /
        (((4 * Real.pi : ℝ) : ℂ) *
          referenceDensityDiracDispersion chirality
            (referenceDensityPeriodicComplexMomentum L p)) := by
  rfl

/-! ### Explicit bubble multiplier

```lean
theorem referenceDensityExplicitBubble_eq_formula (L: ℝ) (chirality: Bool)
 (p: ℤ × ℤ):
 referenceDensityExplicitBubble L chirality p =
 referenceDensityDiracDispersion (!chirality)
 (referenceDensityPeriodicComplexMomentum L p) /
 (((4 * Real.pi: ℝ): ℂ) *
 referenceDensityDiracDispersion chirality
 (referenceDensityPeriodicComplexMomentum L p))
```

- Torus size and physical carrier: `L` and integer mode `p` determine physical momentum
 `(2π/L)p` on the periodic dual lattice.
- Chirality: `chirality` selects the denominator dispersion and its opposite chirality the
 numerator dispersion.
- Conclusion: the defined multiplier is exactly `D_{−chirality}(p)/(4πD_chirality(p))`.
- The finite-cutoff convergence to this formula is not asserted by this declaration.
 -/

end TiltedIsing.Impl.RG
