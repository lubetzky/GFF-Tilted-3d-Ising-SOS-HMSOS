-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-! # Analyticity of the normalized terminal connected coefficients -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- At fixed source order the final connected coefficient is a
finite polynomial of normalized labeled moments. Holomorphic
terminal moments and a nonvanishing zero-source denominator
therefore give holomorphy of that coefficient on the same domain. -/
theorem referenceTorus_terminalSourceCoefficient_analyticOnNhd_of_partition
    {I : Type*} [Fintype I] (U : Set ℂ)
    (M : Finset I → ℂ → ℂ) (Z : ℂ → ℂ)
    (hM : ∀ S, AnalyticOnNhd ℂ (M S) U)
    (hZ : AnalyticOnNhd ℂ Z U) (hZ₀ : ∀ g ∈ U, Z g ≠ 0) :
    AnalyticOnNhd ℂ (fun g =>
      MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset I))
        (referenceUV_finiteLog (Fintype.card I)
          (referenceUV_labeledIncrement (fun S => M S g / Z g)))) U := by
  classical
  simp only [referenceUV_labeledLog_coeff]
  apply Finset.analyticOnNhd_fun_sum
  intro r hr
  simp only [smul_eq_mul]
  apply analyticOnNhd_const.mul
  apply Finset.analyticOnNhd_fun_sum
  intro f hf
  by_cases h : Function.Surjective f
  · simp only [if_pos h]
    apply Finset.analyticOnNhd_fun_prod
    intro j hj
    exact (hM _).div hZ hZ₀
  · simp only [if_neg h]
    exact analyticOnNhd_const

end TiltedIsing.Impl.RG
