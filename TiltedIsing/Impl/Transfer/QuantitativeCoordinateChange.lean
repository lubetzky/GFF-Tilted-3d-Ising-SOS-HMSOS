-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftMeanSlope
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTransportSlopes

import Mathlib.Tactic

/-!
# Centered diagonal height for the coordinate change

The definition in §6.1 [`sec:quantitative-coordinate-change`].  The carrier is the
whole-plane perfect honeycomb matching from `LiftMeanSlope.lean`, and the
linear plane uses that law's orientation densities.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The diagonal lift with its limiting density plane subtracted, as
`g(t) = f(t) + ρ₁ t₁ + ρ₂ t₂` in §6.1 [`sec:quantitative-coordinate-change`].
It is defined on the whole matching carrier without exceptional values. -/
noncomputable def quantitativeCoordinateChangeG
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching)
    (t : DiagonalPoint) : ℝ :=
  diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
    lozengeOrientationDensity L 1 * t.2

/-- The physical-to-diagonal vertex chart for the Palm lift.  The `(1,1)` shift is
the reference-face convention in `physicalPalmReferenceHeight`; its inverse is
the source's nonlinear graph map `u = t + e f(t)` after translating from the
unrooted column-height convention (§6.1 [`sec:quantitative-coordinate-change`]). -/
noncomputable def quantitativeCoordinateChangePalmVertexChart
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (z : HexCoord) : HexCoord :=
  physicalHorizontalAnchor M (z + (1, 1))

/-- In the Palm convention the inverse chart is `t = u - e φ(u)`, where
`φ(u)=physicalPalmReferenceHeight M u` (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem quantitativeCoordinateChangePalmVertexChart_eq_subReference
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (z : HexCoord) :
    quantitativeCoordinateChangePalmVertexChart M z =
      (z.1 - physicalPalmReferenceHeight M z,
        z.2 - physicalPalmReferenceHeight M z) := by
  apply Prod.ext <;>
    simp [quantitativeCoordinateChangePalmVertexChart, physicalHorizontalAnchor,
      physicalPalmReferenceHeight] <;> omega

/-- The physical vertex is recovered from its diagonal chart coordinate and its
Palm height, which is the integer-vertex form of `u=t+e f(t)` in the source
(§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem quantitativeCoordinateChangePalmVertexChart_inverse
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) (z : HexCoord) :
    let t := quantitativeCoordinateChangePalmVertexChart M z
    (t.1 + physicalPalmReferenceHeight M z,
      t.2 + physicalPalmReferenceHeight M z) = z := by
  rw [quantitativeCoordinateChangePalmVertexChart_eq_subReference]
  dsimp
  exact Prod.ext (by omega) (by omega)

private theorem diagonalLiftHeight_origin
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching) :
    diagonalLiftHeight M (0, 0) = 0 := by
  have h0 : matchingHeight M (0, 0) = 0 := matchingHeight_zero M
  simpa [diagonalPointOfHexCoord, h0] using diagonalLiftHeight_integer M (0, 0)

/-- The diagonal normalization and the rooted physical reference height agree
at the Palm root.  Here `hroot` is the horizontal orientation-2 event `A₃(o)`;
the graph condition is the proper-lift support on which the physical height is
defined. -/
theorem quantitativeCoordinateChangeG_root_normalization
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (hroot : M.val (blackVertex 0) = 2) :
    quantitativeCoordinateChangeG L M (0, 0) = 0 ∧
      physicalPalmReferenceHeight M (0, 0) = 0 := by
  constructor
  · unfold quantitativeCoordinateChangeG
    rw [diagonalLiftHeight_origin]
    simp
  · exact physicalPalmReferenceHeight_zero M hgraph hroot

/-- `sec:quantitative-coordinate-change#def-g`,
§6.1 [`sec:quantitative-coordinate-change`]. -/
theorem sec_quantitative_coordinate_change_def_g
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching)
    (t : DiagonalPoint) :
    quantitativeCoordinateChangeG L M t =
      diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
        lozengeOrientationDensity L 1 * t.2 ∧
      (M ∈ physicalPalmSection →
        (∀ z : HexCoord,
          diagonalLiftHeight M
              (diagonalPointOfHexCoord (quantitativeCoordinateChangePalmVertexChart M z)) =
            (physicalPalmReferenceHeight M z : ℝ)) ∧
          quantitativeCoordinateChangeG L M (0, 0) = 0 ∧
          physicalPalmReferenceHeight M (0, 0) = 0) := by
  constructor
  · rfl
  · intro hrooted
    refine ⟨?_, ?_, ?_⟩
    · intro z
      rw [diagonalLiftHeight_integer]
      exact_mod_cast physicalHorizontalAnchor_matchingHeight M hrooted.1 (z + (1, 1))
    · exact (quantitativeCoordinateChangeG_root_normalization L M hrooted.1 hrooted.2).1
    · exact (quantitativeCoordinateChangeG_root_normalization L M hrooted.1 hrooted.2).2

/-! ### Statement — `sec:quantitative-coordinate-change#def-g`

Lean node declaration:

```lean
theorem sec_quantitative_coordinate_change_def_g
    (L : StationaryErgodicLozengeLaw)
    (M : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching)
    (t : DiagonalPoint) :
    quantitativeCoordinateChangeG L M t =
      diagonalLiftHeight M t + lozengeOrientationDensity L 0 * t.1 +
        lozengeOrientationDensity L 1 * t.2 ∧
      (M ∈ physicalPalmSection →
        (∀ z : HexCoord,
          diagonalLiftHeight M
              (diagonalPointOfHexCoord (quantitativeCoordinateChangePalmVertexChart M z)) =
            (physicalPalmReferenceHeight M z : ℝ)) ∧
          quantitativeCoordinateChangeG L M (0, 0) = 0 ∧
          physicalPalmReferenceHeight M (0, 0) = 0)
```

- Source hypothesis: a stationary ergodic lozenge law with positive orientation densities (Lemma 6.5 [`lem:positive-density-proper-lift`]), represented by `L : StationaryErgodicLozengeLaw`; its diagonal tiling is `M` in the whole-plane matching carrier.
- Source object: the diagonal height `f(t)` at diagonal position `t` (§6.1 [`sec:quantitative-coordinate-change`]) is `diagonalLiftHeight M` on `DiagonalPoint`.
- Source normalization `f(o) = 0` follows on this carrier by `diagonalLiftHeight_origin`, using the matching-height normalization; it is not added as a premise.
- Source quantifier over `t ∈ ℝ²` is the binder `t : DiagonalPoint`.
- Source definition `g(t) = f(t) + α·t`, with `α = (ρ₁, ρ₂)`, is the first conjunct; `ρᵢ` is `lozengeOrientationDensity L i`.
- Source rooted clause, on the event `A₃(o)`, is the implication from `M ∈ physicalPalmSection`, the existing event restricted to proper graph lifts. Its first conclusion identifies the diagonal height and the Palm physical reference height at every physical vertex, using the physical-to-diagonal anchor chart. Its remaining clauses record `g(0)=0` and `φ(0)=0`, with `φ` represented by `physicalPalmReferenceHeight`.
- The chart is `quantitativeCoordinateChangePalmVertexChart M z`; `quantitativeCoordinateChangePalmVertexChart_eq_subReference` and `_inverse` record the two directions of the nonlinear physical/diagonal coordinate identification.
-/

end TiltedIsing.Impl.Transfer

end
