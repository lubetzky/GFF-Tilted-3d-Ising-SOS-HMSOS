-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Spatial reserve for the complete covariance line differences -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Outside a displacement head the wide rate controls the narrow weight
by a uniform exponential factor. This bound applies after any signed sine
displacements defining the line have already been summed. -/
theorem covarianceLine_tail_le_of_spatialReserve
    {κ κWide s R : ℝ} (hκ : κ ≤ κWide)
    (f : (ℤ × ℤ) → ℂ) (B : ENNReal)
    (hB : (∑' x, ENNReal.ofReal (‖f x‖ * jetKernelOneStepLineWeight κWide s x)) ≤ B) :
    (∑' x : {x : ℤ × ℤ // R ≤ Real.sqrt (s * ‖rgIntegerDisplacement x‖)},
        ENNReal.ofReal (‖f x.val‖ * jetKernelOneStepLineWeight κ s x.val)) ≤
      ENNReal.ofReal (Real.exp (-(κWide - κ) * R)) * B := by
  let W (x : ℤ × ℤ) := ENNReal.ofReal (‖f x‖ * jetKernelOneStepLineWeight κWide s x)
  let A := ENNReal.ofReal (Real.exp (-(κWide - κ) * R))
  calc
    _ ≤ ∑' x : {x : ℤ × ℤ // R ≤ Real.sqrt (s * ‖rgIntegerDisplacement x‖)},
        A * W x.val := by
      apply ENNReal.tsum_le_tsum
      intro x
      let d := Real.sqrt (s * ‖rgIntegerDisplacement x.val‖)
      have h : κ * d ≤ -(κWide - κ) * R + κWide * d := by
        have hh := mul_le_mul_of_nonneg_left x.property (sub_nonneg.mpr hκ)
        linarith only [hh]
      rw [show A * W x.val = ENNReal.ofReal
          (Real.exp (-(κWide - κ) * R) * (‖f x.val‖ * Real.exp (κWide * d))) by
        exact (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm]
      apply ENNReal.ofReal_le_ofReal
      change ‖f x.val‖ * Real.exp (κ * d) ≤ _
      rw [mul_left_comm (Real.exp _), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (norm_nonneg _)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective W).trans hB

/-- The same tail estimate applies to the difference of two admissible
complete lines by paying the two wide line masses once. -/
theorem covarianceLine_sub_tail_le_of_spatialReserve
    {κ κWide s R : ℝ} (hκ : κ ≤ κWide)
    (f g : (ℤ × ℤ) → ℂ) (B C : ENNReal)
    (hB : (∑' x, ENNReal.ofReal (‖f x‖ * jetKernelOneStepLineWeight κWide s x)) ≤ B)
    (hC : (∑' x, ENNReal.ofReal (‖g x‖ * jetKernelOneStepLineWeight κWide s x)) ≤ C) :
    (∑' x : {x : ℤ × ℤ // R ≤ Real.sqrt (s * ‖rgIntegerDisplacement x‖)},
        ENNReal.ofReal (‖f x.val - g x.val‖ * jetKernelOneStepLineWeight κ s x.val)) ≤
      ENNReal.ofReal (Real.exp (-(κWide - κ) * R)) * (B + C) := by
  apply covarianceLine_tail_le_of_spatialReserve hκ (fun x => f x - g x) (B + C)
  calc
    _ ≤ ∑' x, (ENNReal.ofReal (‖f x‖ * jetKernelOneStepLineWeight κWide s x) +
        ENNReal.ofReal (‖g x‖ * jetKernelOneStepLineWeight κWide s x)) := by
      apply ENNReal.tsum_le_tsum
      intro x
      let w := jetKernelOneStepLineWeight κWide s x
      have hw : 0 ≤ w := Real.exp_nonneg _
      have h := mul_le_mul_of_nonneg_right (norm_sub_le (f x) (g x)) hw
      rw [add_mul] at h
      exact (ENNReal.ofReal_le_ofReal h).trans_eq
        (ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) hw) (mul_nonneg (norm_nonneg _) hw))
    _ ≤ _ := ENNReal.tsum_add.trans_le (add_le_add hB hC)

/-- The narrower weighted displacement sum also controls each entry of
the difference, at arbitrary absolute positions. -/
theorem covarianceLine_sub_point_le_sum (p : Fin 2 → ℝ × ℝ)
    (g h : JetKernelOneStepPairingData p) {κ s : ℝ} (hκ : 0 ≤ κ)
    (α β : Option (Fin 2)) (l m : JetLeg × Pt) :
    ENNReal.ofReal (‖sineWickCovariance g.value α β l m -
      sineWickCovariance h.value α β l m‖) ≤
        ∑' x : Pt, ENNReal.ofReal
          (‖sineWickCovariance g.value α β (l.1, x) (m.1, 0) -
            sineWickCovariance h.value α β (l.1, x) (m.1, 0)‖ *
            jetKernelOneStepLineWeight κ s x) := by
  have hAt (G : JetKernelOneStepPairingData p) :
      sineWickCovariance G.value α β (l.1, l.2 - m.2) (m.1, 0) =
        sineWickCovariance G.value α β l m := by
    have ht := sineWickCovariance_translate G.value G.translate α β (-m.2) l m
    simpa only [sub_eq_add_neg, add_neg_cancel] using ht
  let x := l.2 - m.2
  have hw : 1 ≤ jetKernelOneStepLineWeight κ s x := by
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hn : 0 ≤ ‖sineWickCovariance g.value α β (l.1, x) (m.1, 0) -
      sineWickCovariance h.value α β (l.1, x) (m.1, 0)‖ := norm_nonneg _
  rw [← hAt g, ← hAt h]
  exact (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hn hw)).trans
    (ENNReal.le_tsum (f := fun y : Pt => ENNReal.ofReal
      (‖sineWickCovariance g.value α β (l.1, y) (m.1, 0) -
          sineWickCovariance h.value α β (l.1, y) (m.1, 0)‖ *
        jetKernelOneStepLineWeight κ s y)) x)

end TiltedIsing.Impl.RG.Packet3
