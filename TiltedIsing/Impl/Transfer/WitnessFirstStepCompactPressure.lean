-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternPressure
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Compact pressure bounds for the witness cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers RG MeasureTheory

/-- The free pressure varies continuously in the normalized liquid weight
coordinates. On each closed set where one of the weights is one, the
Jensen formula is a continuous parameter integral (§5.1 [`sec:fat-determinant`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem witnessFirstStep_freeDimerPressure_continuous :
    Continuous (fun w : NormalizedLiquidWeight => freeDimerPressure w.toLiquidHoneycombWeights) := by
  classical
  let f (u : ℝ × ℝ) (t : ℝ) : ℝ :=
    Real.posLog ‖(u.1 : ℂ) + (u.2 : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖
  let J (u : ℝ × ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, f u t
  have hfun : Continuous (Function.uncurry f) := by
    have h : Continuous (fun z : (ℝ × ℝ) × ℝ =>
        ‖(z.1.1 : ℂ) + (z.1.2 : ℂ) * Complex.exp (Complex.I * (z.2 : ℂ))‖) := by fun_prop
    exact Real.continuous_posLog.comp h
  have hJ : Continuous J := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hint := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) hfun (isCompact_Icc (a := -Real.pi) (b := Real.pi))
    have heq (u : ℝ × ℝ) :
        (∫ t in -Real.pi..Real.pi, f u t) = ∫ t in Set.Icc (-Real.pi) Real.pi, f u t := by
      rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
    simp only [J, heq]
    change Continuous ((fun _ : ℝ × ℝ => (2 * Real.pi)⁻¹) *
      fun u => ∫ t in Set.Icc (-Real.pi) Real.pi, f u t)
    exact continuous_const.mul hint
  have hunit (v : LiquidHoneycombWeights) (h : v.a = 1) :
      freeDimerPressure v = J (v.b, v.c) := by
    simpa [J, f, pressureRelabelFirstMax, h, Real.posLog_eq_log_max_one (norm_nonneg _)]
      using (fatPatternPositivePressure v).1
  let a (w : NormalizedLiquidWeight) := w.val.1
  let b (w : NormalizedLiquidWeight) := w.val.2.1
  let c (w : NormalizedLiquidWeight) := w.val.2.2
  have ha : Continuous a := continuous_fst.comp continuous_subtype_val
  have hb : Continuous b := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hc : Continuous c := continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  let Sa := {w | a w = 1}
  let Sb := {w | b w = 1}
  let Sc := {w | c w = 1}
  have hSa : IsClosed Sa := isClosed_eq ha continuous_const
  have hSb : IsClosed Sb := isClosed_eq hb continuous_const
  have hSc : IsClosed Sc := isClosed_eq hc continuous_const
  let P (w : NormalizedLiquidWeight) := freeDimerPressure w.toLiquidHoneycombWeights
  have hPa : ContinuousOn P Sa :=
    (hJ.comp (hb.prodMk hc)).continuousOn.congr (fun w hw => hunit w.toLiquidHoneycombWeights hw)
  have hPb : ContinuousOn P Sb := by
    apply (hJ.comp (ha.prodMk hc)).continuousOn.congr
    intro w hw
    let v := w.toLiquidHoneycombWeights
    exact (freeDimerPressure_swapAB v).symm.trans (hunit (swapABLiquidWeights v) hw)
  have hPc : ContinuousOn P Sc := by
    apply (hJ.comp (ha.prodMk hb)).continuousOn.congr
    intro w hw
    let v := w.toLiquidHoneycombWeights
    exact ((freeDimerPressure_swapAB (swapBCLiquidWeights v)).trans
      (freeDimerPressure_swapBC v)).symm.trans
        (hunit (swapABLiquidWeights (swapBCLiquidWeights v)) hw)
  have hcover : Sa ∪ Sb ∪ Sc = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    have hw : max (a w) (max (b w) (c w)) = 1 := w.toLiquidHoneycombWeights.max_eq_one
    rcases le_total (max (b w) (c w)) (a w) with h | h
    · exact Or.inl (Or.inl ((max_eq_left h).symm.trans hw))
    have hbc := (max_eq_right h).symm.trans hw
    rcases le_total (c w) (b w) with h' | h'
    · exact Or.inl (Or.inr ((max_eq_left h').symm.trans hbc))
    · exact Or.inr ((max_eq_right h').symm.trans hbc)
  have hP := (hPa.union_of_isClosed hPb hSa hSb).union_of_isClosed hPc (hSa.union hSb) hSc
  rwa [hcover, continuousOn_univ] at hP

/-- One positive pressure floor applies on a compact set of liquid
weights, as required for the simultaneous first-step reserves in
§5.5.2 [`sec:finite-volume-sources`]. -/
theorem witnessFirstStep_freeDimerPressure_lower_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    ∃ p > 0, ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights :=
  hK.exists_forall_le' witnessFirstStep_freeDimerPressure_continuous.continuousOn
    (fun w _ => (fatPatternPositivePressure w.toLiquidHoneycombWeights).2)

end TiltedIsing.Impl.Transfer
