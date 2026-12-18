-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexVertex
public import TiltedIsing.External.Defs.LozengeNeighbor
public import TiltedIsing.External.Defs.QuotientHex
public import TiltedIsing.External.Defs.SquareTorusOrientationMatching
public import TiltedIsing.External.Defs.PlaneHoneycombMatching
public import TiltedIsing.External.Defs.SquareTorusOrientationMatchingToTorus
public import TiltedIsing.External.Defs.FreeSquareTorusPMF
public import TiltedIsing.External.Defs.PeriodicMatchingToPlane
public import TiltedIsing.External.Defs.SquareHoneycombPeriod
public import TiltedIsing.External.Defs.SquareHoneycombTorusFintype
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.HoneycombTorusMatchingLift_of_injective
public import TiltedIsing.External.Defs.QuotientHexVertex
public import TiltedIsing.External.Defs.QuotientNeighbor
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.HoneycombOffset

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The unconditioned positive free law on the square torus, viewed on its plane-periodic lifts.
The lift is valid since the three local neighbors are distinct for side length `n+3`. -/
noncomputable def freeSquareTorusMeasure (n : ℕ) (w : LiquidHoneycombWeights) :
    Measure PlaneHoneycombMatching := by
  let L := squareHoneycombPeriod n
  letI : Fintype (HexCoord ⧸ L) := squareHoneycombTorusFintype n
  let hL : ∀ v : QuotientHexVertex L, Function.Injective (quotientNeighbor L v) := by
    have squareHoneycombNeighbor_injective (n : ℕ)
        (v : QuotientHexVertex (squareHoneycombPeriod n)) :
        Function.Injective (quotientNeighbor (squareHoneycombPeriod n) v) := by
      have offsetClass_injective (n : ℕ) (i j : Fin 3)
          (hm : (QuotientAddGroup.mk (honeycombOffset i) :
            HexCoord ⧸ squareHoneycombPeriod n) =
            QuotientAddGroup.mk (honeycombOffset j)) : i = j := by
        have hmem : honeycombOffset i - honeycombOffset j ∈ squareHoneycombPeriod n :=
          QuotientAddGroup.eq_iff_sub_mem.mp hm
        change squareTorusResidue n (honeycombOffset i - honeycombOffset j) = 0 at hmem
        have hx : ((honeycombOffset i).1 : ZMod (n+3)) =
            ((honeycombOffset j).1 : ZMod (n+3)) := by
          have hh := congrArg Prod.fst hmem
          exact sub_eq_zero.mp (by simpa [squareTorusResidue, Int.cast_sub] using hh)
        have hy : ((honeycombOffset i).2 : ZMod (n+3)) =
            ((honeycombOffset j).2 : ZMod (n+3)) := by
          have hh := congrArg Prod.snd hmem
          exact sub_eq_zero.mp (by simpa [squareTorusResidue, Int.cast_sub] using hh)
        fin_cases i <;> fin_cases j
        all_goals try rfl
        all_goals
          have hxmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp hx
          have hymod := (ZMod.intCast_eq_intCast_iff _ _ _).mp hy
          have hdiv : ((n + 3 : ℕ) : ℤ) ∣ 1 := by
            first
            | exact Int.modEq_iff_dvd.mp hxmod
            | exact dvd_neg.mp (Int.modEq_iff_dvd.mp hxmod)
            | exact Int.modEq_iff_dvd.mp hymod
            | exact dvd_neg.mp (Int.modEq_iff_dvd.mp hymod)
          have hle := Int.le_of_dvd (by norm_num : (0:ℤ) < 1) hdiv
          omega
      intro i j hij
      rcases v with ⟨q, color⟩
      cases color
      · have hq : q - QuotientAddGroup.mk (honeycombOffset i) =
            q - QuotientAddGroup.mk (honeycombOffset j) := by
          simpa [quotientNeighbor] using congrArg Prod.fst hij
        have hm : (QuotientAddGroup.mk (honeycombOffset i) :
            HexCoord ⧸ squareHoneycombPeriod n) =
            QuotientAddGroup.mk (honeycombOffset j) := by
          exact neg_injective (add_left_cancel (show q + -QuotientAddGroup.mk (honeycombOffset i) =
            q + -QuotientAddGroup.mk (honeycombOffset j) by simpa using hq))
        exact offsetClass_injective n i j hm
      · have hq : q + QuotientAddGroup.mk (honeycombOffset i) =
            q + QuotientAddGroup.mk (honeycombOffset j) := by
          simpa [quotientNeighbor] using congrArg Prod.fst hij
        exact offsetClass_injective n i j (add_left_cancel hq)
    intro v
    exact squareHoneycombNeighbor_injective n v
  exact ((freeSquareTorusPMF n w).map fun M =>
    periodicMatchingToPlane (M.toTorus.lift_of_injective hL)).toMeasure

end TiltedIsing.Impl.Dimers

end
