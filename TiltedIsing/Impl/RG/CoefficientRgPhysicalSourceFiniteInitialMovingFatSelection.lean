-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatCosts

/-! # Moving fat costs on the selected entropy patches

Every planar interior slot of the actual patch selection retains each
incoming orientation on the torus (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers

/-- The white-interior condition of the entropy-patch selection supplies
the complete incoming stencil in quotient coordinates. -/
theorem torusFirstTrees_movingFatSelection_interior
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (j : Fin n) (hj : S.IsWhiteInterior j) :
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    ST.patch j ≠ none ∧ ∀ r, ∃ i, ST.patch i = ST.patch j ∧
      ST.black i = torusFirstTreesIncomingBlack (ST.white j) r := by
  intro ST
  refine ⟨hj.1, fun r => ?_⟩
  obtain ⟨i, hi, hcoord⟩ := hj.2 r
  refine ⟨i, hi, Subtype.ext ?_⟩
  have hneg (x : HexCoord) :
      -honeycombNeighborCoord (-x) r = honeycombWhiteNeighborCoord x r := by
    fin_cases r <;> apply Prod.ext <;>
      simp [honeycombNeighborCoord, honeycombWhiteNeighborCoord] <;> ring
  change -S.black i = honeycombNeighborCoord (-S.white j) r at hcoord
  have hcoord' : S.black i = honeycombWhiteNeighborCoord (S.white j) r := by
    rw [← hneg, ← hcoord, neg_neg]
  let L := rgPeriodLattice T.basis
  change quotientHex L (blackVertex (S.black i)) =
    quotientNeighbor L (quotientHex L (whiteVertex (S.white j))) r
  rw [quotientNeighbor_mk, hcoord']
  rfl

end TiltedIsing.Impl.RG
