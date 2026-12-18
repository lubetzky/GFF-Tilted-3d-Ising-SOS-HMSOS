-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSupportActivity
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumReindex
import TiltedIsing.Impl.RG.FirstTreesPatternFubini
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Positive summation over the ordered words of a support tuple

For fixed supports, the ordered words of different vertices vary
independently. Tonelli's theorem permits this sum before applying the
labelled tree estimate. The lemma works even when a positive sum is
infinite, so it does not presume the desired estimate.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped ENNReal

/-- Collapse the ordered vertex words on each fixed support tuple in
any positive summation whose other factors only depend on the supports. -/
theorem planeTopBareVertexMass_tsum_supports {s : ℕ} (a R : ℝ) (p : ℕ)
    (G : (Fin s → Finset Leg) → ℝ≥0∞) :
    (∑' V : Fin s → PlaneTopBareVertex,
      (∏ i, planeTopBareVertexMass a R p (V i)) * G (planeTopBareVertexSupport ∘ V)) =
      ∑' S : Fin s → Finset Leg, (∏ i, planeTopBareSupportActivity a R p (S i)) * G S :=
  TiltedIsing.Impl.RG.firstTreePatternTuple_tsum s planeTopBareVertexSupport
    (planeTopBareVertexMass a R p) G

/-- Equivalently, first list the ordered bare vertices, then select
the surviving slots of that tuple. -/
@[expose] def planeTopRestoredDatum_byWords (s m : ℕ) :
    (Σ V : Fin s → PlaneTopBareVertex,
      Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (V i).1)) ≃
        PlaneTopRestoredDatum s m where
  toFun x := ⟨fun i => (x.1 i).1, fun t => (x.1 t.1).2 t.2, x.2⟩
  invFun x := ⟨fun i => ⟨x.1 i, fun t => x.2.1 ⟨i, t⟩⟩, x.2.2⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

end TiltedIsing.Impl.Reference.GMT17Native
