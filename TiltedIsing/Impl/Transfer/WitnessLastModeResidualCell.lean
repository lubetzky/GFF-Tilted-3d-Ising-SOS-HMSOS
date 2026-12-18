-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellAverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # Centered-cell second-order quadrature for the residual logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open Set MeasureTheory
open scoped ENNReal

private theorem residualLine_taylor_le (g : ℝ → ℂ) {M : ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 g (Icc 0 1) t‖ ≤ M) :
    ‖g 1 - g 0 - derivWithin g (Icc 0 1) 0‖ ≤ M := by
  have h := taylor_mean_remainder_bound (f := g) (n := 1) zero_le_one
    hg (right_mem_Icc.mpr zero_le_one) hM
  rw [taylorWithinEval_succ, taylor_within_zero_eval] at h
  simpa [iteratedDerivWithin_one, sub_sub] using h

/-- Centering cancels the term linear in the displacement in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. This bound requires second derivatives only on the
segments inside the cell. The function need only be continuous on
the cell itself and can be singular outside it. -/
theorem witnessLastMode_residual_centeredCell_le
    (f : (ℝ × ℝ) → ℂ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ)
    (L : (ℝ × ℝ) →L[ℝ] ℂ) {M : ℝ}
    (hf : ContinuousOn (fun e => f (x + A e)) rgClosedUnitCell)
    (hL : HasFDerivAt f L x)
    (hjets : ∀ e ∈ rgClosedUnitCell,
      let g := fun t : ℝ => f (x + t • A e)
      ContDiffOn ℝ 2 g (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 g (Icc 0 1) t‖ ≤ M) :
    ‖(∫ e in rgClosedUnitCell, f (x + A e)) - f x‖ ≤ M := by
  let U := rgClosedUnitCell
  have hvol : volume U = 1 := by
    unfold U rgClosedUnitCell
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hcomp : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hF : IntegrableOn (fun e => f (x + A e)) U := hf.integrableOn_compact hcomp
  have hC : IntegrableOn (fun _ : ℝ × ℝ => f x) U :=
    integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)
  have hlin : IntegrableOn (fun e => L (A e)) U :=
    (L.continuous.comp A.continuous).continuousOn.integrableOn_compact hcomp
  have hsym (e : ℝ × ℝ) : -e ∈ U ↔ e ∈ U := by
    change (-e.1 ∈ Icc (-(1/2 : ℝ)) (1/2) ∧ -e.2 ∈ Icc (-(1/2 : ℝ)) (1/2)) ↔
      (e.1 ∈ Icc (-(1/2 : ℝ)) (1/2) ∧ e.2 ∈ Icc (-(1/2 : ℝ)) (1/2))
    simp only [mem_Icc]
    constructor <;> rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hneg : MeasurePreserving (fun e : ℝ × ℝ => -e) (volume.restrict U) (volume.restrict U) := by
    have hn : MeasurePreserving (fun t : ℝ => -t) volume volume := by
      refine ⟨continuous_neg.measurable, ?_⟩
      simpa using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
    have hp : MeasurePreserving (fun e : ℝ × ℝ => -e) volume volume := by
      rw [Measure.volume_eq_prod]
      exact hn.prod hn
    have hh := hp.restrict_preimage (show MeasurableSet U from measurableSet_Icc.prod measurableSet_Icc)
    rwa [show (fun e : ℝ × ℝ => -e) ⁻¹' U = U from Set.ext hsym] at hh
  have hi : (∫ e in U, L (A e)) = 0 := by
    have hh := hneg.integral_comp' (f := MeasurableEquiv.neg (ℝ × ℝ)) (fun e => L (A e))
    simp only [MeasurableEquiv.neg_apply, map_neg, integral_neg] at hh
    exact (CharZero.neg_eq_self_iff.mp hh)
  let R := fun e => f (x + A e) - f x - L (A e)
  have hR (e : ℝ × ℝ) (he : e ∈ U) : ‖R e‖ ≤ M := by
    let g := fun t : ℝ => f (x + t • A e)
    have h0 : HasDerivAt (fun t : ℝ => x + t • A e) (A e) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A e)).const_add x
    have hd : HasDerivAt g (L (A e)) 0 := by
      exact (show HasFDerivAt f L (x + (0 : ℝ) • A e) by simpa using hL).comp_hasDerivAt 0 h0
    have hh := residualLine_taylor_le g (hjets e he).1 (hjets e he).2
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one))] at hh
    simpa [R, g] using hh
  have h := norm_setIntegral_le_of_norm_le_const
    (show volume U < ∞ by rw [hvol]; exact ENNReal.one_lt_top) hR
  have heq : (∫ e in U, R e) = (∫ e in U, f (x + A e)) - f x := by
    have hsub : IntegrableOn (fun e => f (x + A e) - f x) U := hF.sub hC
    calc
      _ = (∫ e in U, f (x + A e) - f x) - (∫ e in U, L (A e)) := integral_sub hsub hlin
      _ = _ := by
        rw [integral_sub hF hC, hi, sub_zero, integral_const, Measure.real_def,
          Measure.restrict_apply_univ, hvol, ENNReal.toReal_one, one_smul]
  rwa [heq, Measure.real_def, hvol, ENNReal.toReal_one, mul_one] at h

end TiltedIsing.Impl.Transfer
