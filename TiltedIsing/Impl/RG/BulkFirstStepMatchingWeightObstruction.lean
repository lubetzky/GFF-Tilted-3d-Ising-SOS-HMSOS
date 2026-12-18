-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFreeEdges
public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalFreeGaussian
import Mathlib.Tactic

/-! # Regression checks for the physical weight convention

The former weight obstruction is resolved by the provider convention.
Orientations `0,1,2` now carry `c,b,a`, as required by the frozen endpoints
and the symbol in §5.1 [`sec:fat-determinant`]. These are helper declarations, not the
finite-window source node. The historical mismatch declarations are removed
because their statements are false under the corrected definition.

Statement for `firstBulkCanonicalEdgeWeight_physical`: arbitrary liquid
`w`, black coordinate `p` and orientation `r`; the canonical unit-twist
coefficient equals the frozen physical weight at exactly the same endpoints.

Statement for `firstBulkFreeSourceCoefficient_physical`: the same `w,p,r`
and arbitrary complex source `z`; the full canonical source coefficient is
`planeEdgeWeight * (exp z - 1)`, as in Remark 4.5 [`rem:rg-sources`], with no restriction on `z`.
-/

/-!
## Verbatim compatibility statement

```lean
theorem firstBulkCanonicalEdgeWeight_physical (w : LiquidHoneycombWeights)
    (p : HexCoord) (r : Fin 3) :
    rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (blackVertex p, whiteVertex (honeycombNeighborCoord p r)) =
        (planeEdgeWeight w p (honeycombNeighborCoord p r) : ℂ)
```

* Hypotheses: only the liquid carrier `w`; no `a = c` condition.
* Quantifiers: every physical black coordinate `p` and direction `r`.
* Conclusion: exact equality at the same endpoints, in the frozen
  convention of §5.1 [`sec:fat-determinant`], for the source factor of Remark 4.5 [`rem:rg-sources`].

```lean
theorem firstBulkFreeSourceCoefficient_physical (w : LiquidHoneycombWeights)
    (p : HexCoord) (r : Fin 3) (z : ℂ) :
    firstSourceFreeCoefficient w (fun _ => 1) (fun _ => z) (p, r) =
      (planeEdgeWeight w p (honeycombNeighborCoord p r) : ℂ) *
        (Complex.exp z - 1)
```

* Hypotheses: the same liquid carrier and physical edge.
* Quantifier: every complex source `z`, independent of the interaction window.
* Conclusion: the full pure-source coefficient of Remark 4.5 [`rem:rg-sources`] uses the
  same physical `K(e)` as the frozen inverse kernel.
-/

public section
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The convention agrees with the frozen physical coefficient
at every actual edge, without a symmetry condition on the liquid weights. -/
theorem firstBulkCanonicalEdgeWeight_physical (w : LiquidHoneycombWeights)
    (p : HexCoord) (r : Fin 3) :
    rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (blackVertex p, whiteVertex (honeycombNeighborCoord p r)) =
        (planeEdgeWeight w p (honeycombNeighborCoord p r) : ℂ) :=
  rgPlanarBerezinEdgeCoefficient_blackNeighbor w p r

/-- The actual pure source has the physical edge weight and the complete
exponential source factor, for arbitrary source values (Remark 4.5 [`rem:rg-sources`]). -/
theorem firstBulkFreeSourceCoefficient_physical (w : LiquidHoneycombWeights)
    (p : HexCoord) (r : Fin 3) (z : ℂ) :
    firstSourceFreeCoefficient w (fun _ => 1) (fun _ => z) (p, r) =
      (planeEdgeWeight w p (honeycombNeighborCoord p r) : ℂ) *
        (Complex.exp z - 1) := by
  unfold firstSourceFreeCoefficient
  rw [firstBulkCanonicalEdgeWeight_physical]

/-- Reorientation of each original pattern edge retains exactly the
physical weight and its original directional twist. -/
theorem firstBulkCanonicalEdgeWeight_twisted_physical (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (e : HexVertex × HexVertex) :
    rgPlanarBerezinEdgeCoefficient w y e =
      (planeEdgeWeight w (firstNodeOrientEdge e).1 (firstNodeOrientEdge e).2 : ℂ) *
        y (edgeOrientation e.1 e.2) := by
  unfold rgPlanarBerezinEdgeCoefficient firstNodeOrientEdge
  rw [rgBerezinLiquidEdgeWeight_eq_planeEdgeWeight w (tileBlackAnchor e)]

/-- The entire interaction edge product, before Gaussian integration,
is the physical edge product on the same reoriented partial matching.
There is no symmetry assumption on the liquid weights. -/
theorem firstBulkCanonicalPatternEdgeProduct_physical (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (P : RGPlanarPattern) :
    (∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e) =
      ∏ e ∈ (firstNodePattern P).edges,
        (planeEdgeWeight w e.1 e.2 : ℂ) *
          y (edgeOrientation (blackVertex e.1) (whiteVertex e.2)) := by
  classical
  have hinj : Set.InjOn firstNodeOrientEdge (rgPlanarPatternEdges P) := by
    intro e he f hf h
    exact firstNodePattern_edge_eq_of_shared P e he f hf
      (Or.inl (congrArg Prod.fst h))
  change _ = ∏ e ∈ (rgPlanarPatternEdges P).image firstNodeOrientEdge, _
  rw [Finset.prod_image hinj]
  apply Finset.prod_congr rfl
  intro e he
  rw [firstBulkCanonicalEdgeWeight_twisted_physical]
  congr 2
  exact (edgeOrientation_blackNeighbor (tileBlackAnchor e) (edgeOrientation e.1 e.2)).symm

end TiltedIsing.Impl.RG
