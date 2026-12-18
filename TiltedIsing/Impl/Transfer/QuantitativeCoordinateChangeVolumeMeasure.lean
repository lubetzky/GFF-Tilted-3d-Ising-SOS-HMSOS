-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeChart

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Measure preservation of the signed-volume chart

The chart in §6.1 [`sec:quantitative-coordinate-change`], is a composition of two
shears. This module proves that the chart preserves product Lebesgue measure,
which is the measure-theoretic form of its Jacobian-one statement.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The physical chart as a map from diagonal-base/vertical coordinates to
physical-base/vertical coordinates (§6.1 [`sec:quantitative-coordinate-change`]). -/
def coordinateChangePhysicalProdChart (α : DiagonalPoint)
    (p : DiagonalPoint × ℝ) : DiagonalPoint × ℝ :=
  let z := p.2 - α.1 * p.1.1 - α.2 * p.1.2
  ((p.1.1 + z, p.1.2 + z), z)

/-- The two-shear physical chart preserves product Lebesgue measure. -/
theorem coordinateChangePhysicalProdChart_measurePreserving (α : DiagonalPoint) :
    MeasurePreserving (coordinateChangePhysicalProdChart α)
      ((volume : Measure DiagonalPoint).prod volume)
      ((volume : Measure DiagonalPoint).prod volume) := by
  let mDiag : Measure DiagonalPoint := volume
  let mReal : Measure ℝ := volume
  let mDomain := mDiag.prod mReal
  let dot : DiagonalPoint → ℝ := fun t => α.1 * t.1 + α.2 * t.2
  have hfirst : MeasurePreserving
      (fun p : DiagonalPoint × ℝ => (p.1, p.2 - dot p.1)) mDomain mDomain := by
    refine MeasurePreserving.skew_product (f := id)
      (g := fun t r => r - dot t) (MeasurePreserving.id mDiag) ?_ ?_
    · fun_prop
    · filter_upwards [] with t
      have htrans := measurePreserving_add_left mReal (-(dot t))
      have hfun : (fun r : ℝ => r - dot t) = (fun r => -(dot t) + r) := by
        funext r
        ring
      rw [hfun]
      exact htrans.map_eq
  have hbase : MeasurePreserving
      (fun p : ℝ × DiagonalPoint => (p.1, p.2 + (p.1, p.1)))
        (mReal.prod mDiag) (mReal.prod mDiag) := by
    refine MeasurePreserving.skew_product (f := id)
      (g := fun z t => t + (z, z)) (MeasurePreserving.id mReal) ?_ ?_
    · fun_prop
    · filter_upwards [] with z
      exact (measurePreserving_add_right mDiag (z, z)).map_eq
  have hswap : MeasurePreserving Prod.swap (mDomain) (mReal.prod mDiag) :=
    Measure.measurePreserving_swap
  have hswapBack : MeasurePreserving Prod.swap (mReal.prod mDiag) mDomain :=
    Measure.measurePreserving_swap
  have hsecond : MeasurePreserving
      (fun p : DiagonalPoint × ℝ => (p.1 + (p.2, p.2), p.2)) mDomain mDomain := by
    have hmap :
        (Prod.swap ∘ (fun p : ℝ × DiagonalPoint =>
          (p.1, p.2 + (p.1, p.1))) ∘ Prod.swap) =
          (fun p : DiagonalPoint × ℝ => (p.1 + (p.2, p.2), p.2)) := by
      funext p
      rcases p with ⟨t, z⟩
      rfl
    rw [← hmap]
    exact hswapBack.comp (hbase.comp hswap)
  have hcomp := hsecond.comp hfirst
  change MeasurePreserving (coordinateChangePhysicalProdChart α) mDomain mDomain
  have hmap :
      ((fun p : DiagonalPoint × ℝ => (p.1 + (p.2, p.2), p.2)) ∘
        (fun p : DiagonalPoint × ℝ => (p.1, p.2 - dot p.1))) =
        coordinateChangePhysicalProdChart α := by
    funext p
    rcases p with ⟨t, r⟩
    ext <;> simp [coordinateChangePhysicalProdChart, dot] <;> ring
  rw [← hmap]
  exact hcomp

/-! ### Statement — product-volume Jacobian helper

```lean
theorem coordinateChangePhysicalProdChart_measurePreserving (α : DiagonalPoint) :
    MeasurePreserving (coordinateChangePhysicalProdChart α)
      ((volume : Measure DiagonalPoint).prod volume)
      ((volume : Measure DiagonalPoint).prod volume)
```

- Source inputs `(t,r)` and physical outputs `(u,z)`: the domain and codomain product coordinates.
- Source chart equations `z=r-α·t`, `u=t+ez`: `coordinateChangePhysicalProdChart`.
- Source Jacobian-one conclusion: `MeasurePreserving` for product Lebesgue measure.
- This is a helper for the proof of Proposition 6.6 [`prop:physical-height-transfer`]; the physical piecewise-graph region identification remains a separate source geometric input. -/

end TiltedIsing.Impl.Transfer

end
