-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellTaylor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The Hessian correction in normalized real cell coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open Set MeasureTheory
open scoped ENNReal

/-- The centered unit square represents the reciprocal cell after the
linear change of variables. Its boundary carries zero Lebesgue mass. -/
@[expose] def rgClosedUnitCell : Set (ℝ × ℝ) :=
  Icc (-(1/2 : ℝ)) (1/2) ×ˢ Icc (-(1/2 : ℝ)) (1/2)

private theorem rgClosedUnitCell_volume : volume rgClosedUnitCell = 1 := by
  unfold rgClosedUnitCell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

private theorem rgClosedUnitCell_integral_neg (f : ℝ × ℝ → ℝ) :
    (∫ e in rgClosedUnitCell, f (-e)) = ∫ e in rgClosedUnitCell, f e := by
  have hs : MeasurableSet rgClosedUnitCell := measurableSet_Icc.prod measurableSet_Icc
  have hpre : (fun e : ℝ × ℝ => -e) ⁻¹' rgClosedUnitCell = rgClosedUnitCell := by
    ext e
    change (-e.1 ∈ Icc (-(1/2 : ℝ)) (1/2) ∧ -e.2 ∈ Icc (-(1/2 : ℝ)) (1/2)) ↔
      (e.1 ∈ Icc (-(1/2 : ℝ)) (1/2) ∧ e.2 ∈ Icc (-(1/2 : ℝ)) (1/2))
    have h (u : ℝ) : -u ∈ Icc (-(1/2 : ℝ)) (1/2) ↔ u ∈ Icc (-(1/2 : ℝ)) (1/2) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [h, h]
  have hreal : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨continuous_neg.measurable, ?_⟩
    simpa using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
  have hneg : MeasurePreserving (fun e : ℝ × ℝ => -e) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hreal.prod hreal
  have hp := hneg.restrict_preimage hs
  rw [hpre] at hp
  exact hp.integral_comp' (f := MeasurableEquiv.neg (ℝ × ℝ)) f

/-- Centered-cell Taylor quadrature in unit-area coordinates. The
quadratic correction is the integral against the common second moment
of the cell and the entire remaining error is cubic (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgCenteredCellAverage_taylor_le (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ) {M L : ℝ}
    (hM : 0 ≤ M)
    (hA : ∀ e ∈ rgClosedUnitCell, ‖A e‖ ≤ L)
    (hthird : ∀ e ∈ rgClosedUnitCell, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 f (x + t • A e)‖ ≤ M) :
    |(∫ e in rgClosedUnitCell, f (x + A e)) - f x -
      (∫ e in rgClosedUnitCell, iteratedFDeriv ℝ 2 f x (fun _ => A e)) / 2| ≤ M * L^3 / 6 := by
  let S := rgClosedUnitCell
  let U := fun e => f (x + A e)
  let V := fun e => f (x - A e)
  let H := fun e => iteratedFDeriv ℝ 2 f x (fun _ => A e)
  let R := fun e => (U e + V e) / 2 - f x - H e / 2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hν : volume S = 1 := rgClosedUnitCell_volume
  have hcU : Continuous U := hf.continuous.comp (continuous_const.add A.continuous)
  have hcV : Continuous V := hf.continuous.comp (continuous_const.sub A.continuous)
  have hcH : Continuous H :=
    (iteratedFDeriv ℝ 2 f x).cont.comp (continuous_pi fun _ => A.continuous)
  have hiU : IntegrableOn U S volume := hcU.continuousOn.integrableOn_compact hS
  have hiV : IntegrableOn V S volume := hcV.continuousOn.integrableOn_compact hS
  have hiH : IntegrableOn H S volume := hcH.continuousOn.integrableOn_compact hS
  have hi_const : IntegrableOn (fun _ : ℝ × ℝ => f x) S :=
    integrableOn_const (by rw [hν]; exact ENNReal.one_ne_top)
  have hsym : (∫ e in S, V e) = ∫ e in S, U e := by
    simpa only [U, V, map_neg, sub_eq_add_neg] using rgClosedUnitCell_integral_neg U
  have heq : (∫ e in S, R e) =
      (∫ e in S, U e) - f x - (∫ e in S, H e) / 2 := by
    change (∫ e in S, ((U e + V e) / 2 - f x) - H e / 2) = _
    have h_i : IntegrableOn (fun e => (U e + V e) / 2) S volume :=
      (hiU.add hiV).div_const 2
    have h_sub : IntegrableOn (fun e => (U e + V e) / 2 - f x) S volume :=
      h_i.sub hi_const
    rw [integral_sub h_sub (hiH.div_const 2), integral_sub h_i hi_const,
      integral_div, integral_add hiU hiV, integral_div, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, hν, ENNReal.toReal_one, one_smul, hsym]
    ring
  have hbound (e : ℝ × ℝ) (he : e ∈ S) : ‖R e‖ ≤ M * L^3 / 6 := by
    rw [Real.norm_eq_abs]
    exact (rgCenteredTaylor_le f hf x (A e) (hthird e he)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hA e he) 3) hM) (by norm_num))
  have h := norm_setIntegral_le_of_norm_le_const
    (show volume S < ∞ by rw [hν]; exact ENNReal.one_lt_top) hbound
  rw [heq, Real.norm_eq_abs, Measure.real_def, hν, ENNReal.toReal_one, mul_one] at h
  exact h

end TiltedIsing.Impl.Transfer

end
