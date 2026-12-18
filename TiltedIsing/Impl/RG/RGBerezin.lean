-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.ExpAdd
public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.External.Defs.PlaneEdgeWeight

/-!
# The unnormalized torus Berezin generating function

The definition is Remark 4.5 [`rem:rg-sources`]. It reuses `RGTorusShape`, the quotient
honeycomb, and the admissible connected pattern coefficients; black and white quotient
coordinates are indexed by the same finite coordinate quotient and the Grassmann pair
convention.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns
open Classical

noncomputable instance rgBerezinVertexFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

noncomputable instance rgBerezinCoordinateFintype (T : RGTorusShape) :
    Fintype (HexCoord ⧸ rgPeriodLattice T.basis) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Finite (HexCoord ⧸ rgPeriodLattice T.basis) :=
    Finite.of_injective (fun q => (q, false)) (by intro q r h; exact congrArg Prod.fst h)
  exact Fintype.ofFinite _

/-- The finite coordinate quotient used to label each color class in the Grassmann algebra. -/
noncomputable def rgBerezinCoordinateIndex (T : RGTorusShape) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃
      HexCoord ⧸ rgPeriodLattice T.basis :=
  (Fintype.equivFin (HexCoord ⧸ rgPeriodLattice T.basis)).symm

/-- The black endpoint of a geometric edge orbit is its label. -/
def rgBerezinBlackEndpoint {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    QuotientHexVertex (rgPeriodLattice T.basis) := e.1.1

/-- The white endpoint follows the orbit's orientation-labelled neighbor map. -/
def rgBerezinWhiteEndpoint {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    QuotientHexVertex (rgPeriodLattice T.basis) := rgTorusEdgeWhiteEndpoint e

/-- Orientation weight `ω_r` in the frozen physical endpoint convention:
orientations `0,1,2` carry `c,b,a` (§5.1 [`sec:fat-determinant`]). -/
def rgBerezinLiquidEdgeWeight (w : LiquidHoneycombWeights) (r : Fin 3) : ℂ :=
  if r = 0 then (w.c : ℂ) else if r = 1 then (w.b : ℂ) else (w.a : ℂ)

/-- The orientation weight is exactly the frozen physical edge weight at
its actual endpoints, for every liquid weight and every position. -/
theorem rgBerezinLiquidEdgeWeight_eq_planeEdgeWeight (w : LiquidHoneycombWeights)
    (p : HexCoord) (r : Fin 3) :
    rgBerezinLiquidEdgeWeight w r =
      (Dimers.planeEdgeWeight w p (honeycombNeighborCoord p r) : ℂ) := by
  rcases p with ⟨px, py⟩
  fin_cases r <;>
    simp [rgBerezinLiquidEdgeWeight, Dimers.planeEdgeWeight, honeycombNeighborCoord,
      Prod.mk.injEq] <;> omega

/-- The source edge coefficient `K_y(e)=ω_r y_r`, with the orientation determined by the
quotient-neighbor map (Remark 4.5 [`rem:rg-sources`]). -/
noncomputable def rgBerezinEdgeCoefficient (T : RGTorusShape)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (e : RGTorusEdgeOrbit T) : ℂ :=
  rgBerezinLiquidEdgeWeight w e.2 * y e.2

/-- The edge-source-weighted pair `K_y(e)e^{A(e)} ψ_b ψ_w` in paired order. -/
noncomputable def rgBerezinEdgeTerm (T : RGTorusShape)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ)
    (e : RGTorusEdgeOrbit T) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) := by
  let b := rgBerezinBlackEndpoint e
  let v := rgBerezinWhiteEndpoint e
  exact (rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)) •
    pair ((rgBerezinCoordinateIndex T).symm b.1) ((rgBerezinCoordinateIndex T).symm v.1)

/-- All undirected edges of the quotient honeycomb, reused from the graph. -/
noncomputable def rgBerezinEdges (T : RGTorusShape) : Finset (RGTorusEdgeOrbit T) :=
  Finset.univ

/-- The free edge-source sum in the exponent of `eq:rg-berezin`. -/
noncomputable def rgBerezinFreeSource (T : RGTorusShape) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ∑ e ∈ rgBerezinEdges T, rgBerezinEdgeTerm T w y A e

/-- The interaction-pattern potential in the exponent of `eq:rg-berezin`. -/
noncomputable def rgBerezinPatternPotential {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ∑ P : RGTorusPattern T,
    ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) •
      (P.1.toList.map fun e => rgBerezinEdgeTerm T w y A e).prod

/-- The unnormalized torus Berezin generating function `fZ_{β,Λ}(y,A)`, defined as the
Berezin integral of the free edge-source term plus the interaction-pattern potential
(Remark 4.5 [`rem:rg-sources`]). The nilpotent exponential is used without any determinant or nonsingularity
condition, so singular twists are included. -/
noncomputable def rgBerezin {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (_hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) : ℂ := by
  let V := rgBerezinFreeSource T w y A +
    rgBerezinPatternPotential D β ξ T hT w y A
  exact berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (IsNilpotent.exp V)

/-! ### Statement — `eq:rg-berezin`

Lean statement, verbatim:

```lean
noncomputable def rgBerezin {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (_hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) : ℂ := by
  let V := rgBerezinFreeSource T w y A +
    rgBerezinPatternPotential D β ξ T hT w y A
  exact berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (IsNilpotent.exp V)
```

- Coefficient family and torus: `D`, `β`, `ξ`, `T`, and the range and torus membership proofs.
- Liquid orientation weights and twists: `w`, `y`, and `_hy : y 0 = 1`; orientation indices
  `0,1,2` represent the source labels `1,2,3`.
- Arbitrary edge-source collection `A`: the function on geometric edge orbits labelled by their
  black endpoint and orientation, retaining parallel directions on short quotients.
- Free term `Σ_e K_y(e)e^{A(e)}ψ_bψ_w`: `rgBerezinFreeSource`, built from the quotient graph
  edge set, `rgBerezinEdgeCoefficient`, and the black-white `pair` order.
- Interaction potential `Σ_P c(P)∏_{e∈P}K_y(e)e^{A(e)}ψ_bψ_w`: `rgBerezinPatternPotential`,
  summed over the connected torus patterns and using `D.torusCoefficient`.
- Unnormalized Berezin integral of the exponential: the body applies `berezin` to the nilpotent
  exponential of the sum of those two terms. No determinant inverse or nonsingularity premise is
  used.
- Source object `K_y(e)`: `e.2` is the orientation label and endpoints come from the `quotientNeighbor`; no second honeycomb graph is introduced.
-/

end TiltedIsing.Impl.RG

