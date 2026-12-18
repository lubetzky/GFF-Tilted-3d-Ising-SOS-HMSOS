-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledSubword
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsAnalyticSeries
import Mathlib.Tactic

/-! # Cauchy pay for every finite labelled activity coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

/-- A common analytic disc bound controls the absolute activity sum in
every labelled derivative coordinate at any fixed word length. -/
theorem allWordLabelledJet_norm_summable_of_disc
    {I X B : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (x : X) (m : ℕ) (v : Fin m → X) (f : I → X → B)
    (R : ℝ) (hR : 0 < R) (A : I → ℝ) (hA : Summable A)
    (ha : ∀ i, AnalyticOnNhd ℂ (f i) (ball x R))
    (hbound : ∀ i y, y ∈ ball x R → ‖f i y‖ ≤ A i) :
    Summable (fun i => ‖allWordLabelledJet x m v (f i)‖) := by
  apply allWordLabelledJet_norm_summable m
  intro mask
  let k := allWordSubwordLength m mask
  let u := allWordSubword m mask v
  let d := R/(2*((k : ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have hRad : R/2 + k*d ≤ R := by
    have hT : (k : ℝ)*d ≤ ((k : ℝ)+1)*d :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le
    have hE : ((k : ℝ)+1)*d = R/2 := by unfold d; field_simp
    linarith
  let C := (2/d)^k * ∏ i : Fin k, ‖u i‖
  have hDom (i : I) : ‖AllWordLabelledJet.coeff m mask (allWordLabelledJet x m v (f i))‖ ≤ A i*C := by
    rw [allWordLabelledJet_coeff_eq_iteratedFDeriv _ _ _ _ _ (ha i x (mem_ball_self hR))]
    have hh := norm_iteratedFDeriv_le_of_ball_bound hd (ha i) (hbound i)
      k (R/2) hRad x (mem_ball_self (half_pos hR))
    exact ((iteratedFDeriv ℂ k (f i) x).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by unfold C; ring))
  exact (hA.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) hDom

end TiltedIsing.Impl.RG.Packet3

