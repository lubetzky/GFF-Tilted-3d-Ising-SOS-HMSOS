-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.PlaneMatchingLocalWeight
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.HexVertex

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The finite-region DLR condition for the weighted honeycomb dimer specification. For each
finite vertex set, the conditional average of every local observable, tested against every
measurable exterior event, equals the normalized sum over all complete matchings agreeing with
the sampled matching outside that set, weighted by the product of the interior black-edge
weights. This is the finite-region conditional weighted matching law of KOS06, §2.2. -/
def IsDimerGibbsMeasure (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) : Prop := by
  classical
  exact ∀ (S : Finset HexVertex) (f : (S → Fin 3) → ℝ)
    (A : Set PlaneHoneycombMatching), MeasurableSet A →
    (∀ M N, (∀ v, v ∉ S → M.val v = N.val v) → (M ∈ A ↔ N ∈ A)) →
    ∫ M in A, f (fun v => M.val v.1) ∂μ =
    ∫ M in A,
        ((∑' N : PlaneHoneycombMatching,
          if ∀ v, v ∉ S → N.val v = M.val v then
            planeMatchingLocalWeight w S N * f (fun v => N.val v.1)
          else 0) /
          (∑' N : PlaneHoneycombMatching,
            if ∀ v, v ∉ S → N.val v = M.val v then
              planeMatchingLocalWeight w S N
            else 0)) ∂μ

end TiltedIsing.Impl.Dimers

end
