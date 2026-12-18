-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement

/-! # The selected diagonal event mass used by Route D -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Transfer
open scoped Classical Topology

/-- A compact choice of weights with uniform canonical mass at the prescribed diagonal counts. -/
def SelectedDiagonalMass (F : Family) : Prop :=
  ∃ K : Set NormalizedLiquidWeight, IsCompact K ∧ ∃ c > (0 : ℝ),
    ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ n a b : ℕ+, N ≤ (n : ℕ) →
    let ξ : ℝ × ℝ := ((a : ℝ)/n, (b : ℝ)/n)
    ∀ hx : ξ ∈ F.K, ∀ hd : (n,a,b) ∈ (F.D.slice β).diagonalTori,
    let D := F.D.slice β
    let T := coefficientRgSelectedDiagonalTorus D n a b hd
    let hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
    let hξ := coefficientRgSlopeMemSlice F.range hx β
    ∃ w ∈ K, ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T),
      c ≤ @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
        (coefficientRgCanonicalLaw D hb hξ T hT w.toLiquidHoneycombWeights hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n a b) _

end TiltedIsing.Impl.RG.Weak51
