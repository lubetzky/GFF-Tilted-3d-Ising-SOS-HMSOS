-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MixedSummandSplit

/-!
# Periodic coefficient in a compatible tiling

This exposes the periodic version of the mixed coefficient from eq. (3.9) [`eq:mixed-coefficient`], in the periodic locality setting at §4.1.1 [`sec:canonical-extension`]. Its summands are exactly the
compatible nonempty defect families with connected enlarged-pattern overlap graph and union
equal to the prescribed pattern.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
noncomputable section

/-! ### `lem:periodic-locality#periodic-coefficient`, §4.1.1 [`sec:canonical-extension`] -/

/-- The full periodic-fiber coefficient of a finite torus pattern. The periodic reference `h`
records the compatible tiling, while `z` supplies the defect activities; the extended sum over
compatible defect families is the periodic version of `eq:mixed-coefficient`
(eq. (3.9) [`eq:mixed-coefficient`]; §4.1.1 [`sec:canonical-extension`]). -/
def periodicLocalityCoefficient {n Θ₁ Θ₂ : ℕ+}
    (h : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedCoefficient h z B L R hR P

end
end TiltedIsing.Impl.RG

/-!
## `lem:periodic-locality#periodic-coefficient`

Verbatim Lean declaration:

```lean
def periodicLocalityCoefficient {n Θ₁ Θ₂ : ℕ+}
    (h : PeriodicFootprintReference n Θ₁ Θ₂)
    (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedCoefficient h z B L R hR P
```

* Physical periods `Γ` and compatible tiling `h`: the indices `n, Θ₁, Θ₂` and the periodic
  reference `h : PeriodicFootprintReference n Θ₁ Θ₂`.
* Defect activities and the fixed geometry scales: `z` represents `z_{β,h}`, while `B`, `L`,
  `R`, and `hR` are the scale inputs of the already-proved periodic mixed-coefficient sum.
* Finite pattern `P` in the tiling: `P : Finset (PeriodicTile n Θ₁ Θ₂)`; finiteness is built
  into the carrier, and the mixed-summand predicate retains exactly patterns arising as a
  connected union of enlarged patterns.
* Periodic version of `eq:mixed-coefficient`: the right-hand side
  `periodicMixedCoefficient h z B L R hR P`, whose defining sum ranges over transverse-torus
  defect families satisfying `IsPeriodicMixedSummand` (compatibility, connected overlap, and
  union equal to `P`).
-/

