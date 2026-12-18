-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HoneycombTorusMatching
public import TiltedIsing.External.Defs.HoneycombTorusMatchingOrientation
public import TiltedIsing.External.Defs.PeriodicHoneycombMatching
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.QuotientNeighbor
public import TiltedIsing.External.Defs.BlackVertex
public import TiltedIsing.External.Defs.HoneycombNeighborCoord
public import TiltedIsing.External.Defs.HoneycombOffset
public import TiltedIsing.External.Defs.HoneycombWhiteNeighborCoord
public import TiltedIsing.External.Defs.WhiteVertex

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Filter
open scoped BigOperators

/-- Lift a quotient matching to a periodic plane matching.
Local injectivity is used only in this generic helper. -/
noncomputable def HoneycombTorusMatching.lift_of_injective {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L)
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) : PeriodicHoneycombMatching L :=
  ⟨fun v => M.orientation (quotientHex L v),
    (by intro v w h; exact congrArg M.orientation h), by
      have quotientNeighbor_involutive (L : AddSubgroup HexCoord) (i : Fin 3) :
          Function.Involutive (fun v => quotientNeighbor L v i) := by
        rintro ⟨p, b⟩
        cases b <;> simp [quotientNeighbor]
      have quotientNeighbor_mk (L : AddSubgroup HexCoord) (v : HexVertex) (i : Fin 3) :
          quotientNeighbor L (quotientHex L v) i = quotientHex L (lozengeNeighbor v i) := by
        rcases v with ⟨⟨x, y⟩, b⟩
        cases b <;> fin_cases i <;>
          simp [quotientNeighbor, quotientHex, lozengeNeighbor, honeycombOffset,
            honeycombNeighborCoord, honeycombWhiteNeighborCoord, blackVertex, whiteVertex,
            ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_neg, sub_eq_add_neg]
      have HoneycombTorusMatching_orientation_spec {L : AddSubgroup HexCoord}
          (M : HoneycombTorusMatching L) (v : QuotientHexVertex L) :
          M.mate v = quotientNeighbor L v (M.orientation v) := (M.adjacent v).choose_spec
      have HoneycombTorusMatching_orientation_mate_of_injective {L : AddSubgroup HexCoord}
          (M : HoneycombTorusMatching L)
          (hL : ∀ v, Function.Injective (quotientNeighbor L v)) (v : QuotientHexVertex L) :
          M.orientation (M.mate v) = M.orientation v := by
        apply hL (M.mate v)
        rw [← (HoneycombTorusMatching_orientation_spec M), M.involutive, (HoneycombTorusMatching_orientation_spec M) v]
        exact (quotientNeighbor_involutive L _ v).symm
      intro v
      change M.orientation (quotientHex L (lozengeNeighbor v (M.orientation (quotientHex L v)))) = _
      rw [← quotientNeighbor_mk, ← (HoneycombTorusMatching_orientation_spec M),
        (HoneycombTorusMatching_orientation_mate_of_injective M hL)]⟩

end TiltedIsing.Impl.Lozenge

end
