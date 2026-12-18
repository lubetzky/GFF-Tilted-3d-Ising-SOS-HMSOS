-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
import Mathlib.Tactic

/-! # Bare endpoint fields in the first printed shell

The same bare linear field gives the Fourier row on a surviving
occurrence and the physical top line on a contracted occurrence.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem fieldSymbol_at (c : Fin 4) (k : Momentum) (x : Position) (i : Fin 4) :
    fieldSymbol c k (planeFieldAt (x, i)) =
      if i = c then positionCharacter (-k) x else 0 := by
  simp [fieldSymbol, planeFieldAt, Finsupp.linearCombination]

/-- A slow leg of the bare endpoint gives the original-field row of
(2.22), p. 15, and (6.5), pp. 46–47. -/
theorem fieldSymbol_bareFieldAt (c : Fin 4) (k : Momentum) (x : Position) :
    fieldSymbol c k (bareFieldAt x) =
      fermiPrefactor c * fermiPhase c x * positionCharacter (-k) x := by
  classical
  unfold bareFieldAt
  simp only [map_sum, map_smul, fieldSymbol_at, smul_eq_mul, mul_ite, mul_zero]
  simp

/-- The two first-shell bare endpoint legs contract to the signed
original-field line of (2.22), p. 15, and (6.43), p. 53. -/
theorem covariance_bareFieldAt (x y : Position) :
    planeFieldCovariance (dressedLine 0 0) (bareFieldAt x) (bareFieldAt y) =
      planeTopPhysicalLine (x - y) := by
  classical
  simp only [bareFieldAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    planeFieldCovariance_at, smul_eq_mul, dressedLine, Complex.ofReal_zero, planeTopPhysicalLine]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · have hC : planeCovariance 0 0 (x, c) (y, c) =
        planeCovariance 0 0 (x - y, c) (0, c) := by
      simp [planeCovariance]
    have hphase : fermiPhase c x * fermiPhase c y = fermiPhase c (x - y) := by
      calc
        _ = fermiPhase c ((x - y) + y) * fermiPhase c y := by rw [sub_add_cancel]
        _ = _ := by rw [fermiPhase_add, mul_assoc, ← pow_two, fermiPhase_sq, mul_one]
    rw [hC]
    linear_combination
      fermiPrefactor c ^ 2 * planeCovariance 0 0 (x - y, c) (0, c) * hphase
  · intro i _ hi
    simp [planeCovariance, hi]

/-- The entire uncontracted contour at the first shell gives the
bare Fourier determinant of (2.43)–(2.44), p. 18. This is the
all-slow unary contribution of (6.52), p. 54, before the
periodic conserving delta is applied. -/
theorem bareEndpoint_unary_all_slow_symbol (a : ℝ) (e : BareEndpoint)
    (z : ℝ) (color : Fin (2 * (e.degree + 1)) → Fin 4)
    (k : Fin (2 * (e.degree + 1)) → Momentum) :
    let fields := fun i => bareFieldAt (e.sites i)
    e.activity a * selectedNodeFactor 0 z (fun _ => (0 : Fin 1)) fields
        (Function.Embedding.refl _) * wordSymbol fields color k =
      e.activity a * contourSymbol e.sites color k := by
  dsimp only
  rw [selectedNodeFactor_unary_all_slow, mul_one]
  simp only [wordSymbol, contourSymbol, fieldSymbol_bareFieldAt]

end TiltedIsing.Impl.Reference.GMT17Printed
