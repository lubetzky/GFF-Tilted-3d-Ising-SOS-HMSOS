-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Multilinear summation of finite staged word presentations -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

/-- Sum the outgoing costs over the lists representing each slot. The
ordinary lists enter as restored words and the direction lists as plain words. -/
theorem stagedSelectedTupleLists_outgoing_le_atPrescribedRatios_of_tupleCosts
    (w : Window) (ζ ζNext : ℂ) (j : ℕ) (H : ℝ) {n : ℕ}
    (ordinary : Fin n → Bool) (multiplier : ℂ) (C : ℝ≥0∞)
    (cost : Fin n → StagedTerm w → ℝ≥0∞)
    (hTuple : ∀ tt : Fin n → StagedTerm w,
      let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
        multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u n
          (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value)
      stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedFieldDivision w (1 + ζNext)⁻¹ v)) ≤
        C * ∏ i, cost i (tt i))
    (l : Fin n → List (StagedTerm w)) :
    let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
      multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u n
        (fun i => if ordinary i then stagedOrdinaryListValue (l i) else stagedListValue (l i))
    stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedFieldDivision w (1 + ζNext)⁻¹ v)) ≤
      C * ∏ i, ((l i).map (cost i)).sum := by
  classical
  intro v
  let T (i : Fin n) := Fin (l i).length
  let f (i : Fin n) (t : T i) : PreparedCoords w :=
    if ordinary i then ((l i)[t]).ordinaryValue else ((l i)[t]).value
  let term (t : ∀ i, T i) : PreparedCoords w :=
    fun u => multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u n (fun i => f i (t i))
  have hValues (i : Fin n) :
      (if ordinary i then stagedOrdinaryListValue (l i) else stagedListValue (l i)) =
        ∑ t : T i, f i t := by
    cases hi : ordinary i
    · simpa only [hi, Bool.false_eq_true, ite_false, f, T, stagedListValue] using
        (list_map_sum_eq_fin (l i) StagedTerm.value)
    · simpa only [hi, ite_true, f, T, stagedOrdinaryListValue] using
        (list_map_sum_eq_fin (l i) StagedTerm.ordinaryValue)
  have hv : v = ∑ t : (∀ i, T i), term t := by
    funext u
    dsimp only [v]
    simp_rw [hValues]
    rw [MultilinearMap.map_sum, Finset.mul_sum, Finset.sum_apply]
  let L := (stagedLowModeProjection w).comp (stagedFieldDivision w (1 + ζNext)⁻¹)
  let N := stagedNuExt w H (j+1)
  have hZero : N 0 ≤ 0 := (stagedNuExt_zero w H (j+1)).le
  have hAdd (x y : PreparedCoords w) : N (x + y) ≤ N x + N y :=
    stagedNuExt_add_le w H (j+1) x y
  change N (L v) ≤ _
  rw [hv, map_sum]
  calc
    _ ≤ ∑ t : (∀ i, T i), N (L (term t)) :=
      Finset.le_sum_of_subadditive N hZero hAdd _ _
    _ ≤ ∑ t : (∀ i, T i), C * ∏ i, cost i ((l i)[t i]) :=
      Finset.sum_le_sum fun t _ => hTuple (fun i => (l i)[t i])
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg (C * ·)
      let U (i : Fin n) (a : T i) := cost i (l i)[a]
      refine (Fintype.prod_sum U).symm.trans ?_
      exact Finset.prod_congr rfl fun i _ => (list_map_sum_eq_fin (l i) (cost i)).symm

/-- Summing the selected-ratio outgoing tuple prices over the finite presentations. -/
theorem stagedSelectedTupleLists_outgoing_le_of_tupleCosts
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) {n : ℕ}
    (ordinary : Fin n → Bool) (multiplier : ℂ) (C : ℝ≥0∞)
    (cost : Fin n → StagedTerm w → ℝ≥0∞)
    (hTuple : ∀ tt : Fin n → StagedTerm w,
      let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
        multiplier * stagedCumulantTest w g j u n
          (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value)
      stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
        C * ∏ i, cost i (tt i))
    (l : Fin n → List (StagedTerm w)) :
    let v (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
      multiplier * stagedCumulantTest w g j u n
        (fun i => if ordinary i then stagedOrdinaryListValue (l i) else stagedListValue (l i))
    stagedNuExt w H (j+1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
      C * ∏ i, ((l i).map (cost i)).sum :=
  stagedSelectedTupleLists_outgoing_le_atPrescribedRatios_of_tupleCosts w (zAt w g j) (stagedStepZ w g j) j H ordinary multiplier C cost hTuple l

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
