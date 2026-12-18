-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Step3Holds

import Mathlib.Tactic

/-!
# Step (4), part one: decay of the free Green kernel

The free Green kernel `freeGreenKernel w` is the Fourier transform of the integrable function
`freeGreenKernelIntegrand w 0` on the plane (`freeGreenKernel_integrand_integrable`), evaluated at
the lattice point `x`. By the Riemann–Lebesgue lemma (Mathlib,
`tendsto_integral_exp_smul_cocompact`) it tends to zero along the cofinite filter of `ℤ × ℤ`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology FourierTransform
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The linear functional `k ↦ -(x · k)/(2π)` on the plane, for a lattice point `x`. -/
noncomputable def latticeDualPoint (x : ℤ × ℤ) : StrongDual ℝ (ℝ × ℝ) :=
  (-(1 / (2 * Real.pi))) • ((x.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (x.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem latticeDualPoint_apply (x : ℤ × ℤ) (k : ℝ × ℝ) :
    latticeDualPoint x k = -((k.1 * x.1 + k.2 * x.2) / (2 * Real.pi)) := by
  simp only [latticeDualPoint, FunLike.coe_smul, FunLike.coe_add,
    Pi.smul_apply, Pi.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- The lattice dual points leave every compact set, along the cofinite filter. -/
theorem tendsto_latticeDualPoint_cocompact :
    Tendsto latticeDualPoint cofinite (cocompact (StrongDual ℝ (ℝ × ℝ))) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  rw [tendsto_atTop]
  intro R
  have hπ : 0 < Real.pi := Real.pi_pos
  have hfin : {x : ℤ × ℤ | ‖latticeDualPoint x‖ < R}.Finite := by
    have hsub : {x : ℤ × ℤ | ‖latticeDualPoint x‖ < R} ⊆
        Set.Icc (-⌈2 * Real.pi * R⌉) ⌈2 * Real.pi * R⌉ ×ˢ
          Set.Icc (-⌈2 * Real.pi * R⌉) ⌈2 * Real.pi * R⌉ := by
      intro x hx
      have hx : ‖latticeDualPoint x‖ < R := hx
      have hn1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have hn2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h1 := (latticeDualPoint x).le_opNorm ((1 : ℝ), (0 : ℝ))
      have h2 := (latticeDualPoint x).le_opNorm ((0 : ℝ), (1 : ℝ))
      rw [latticeDualPoint_apply, hn1, mul_one, Real.norm_eq_abs, abs_neg] at h1
      rw [latticeDualPoint_apply, hn2, mul_one, Real.norm_eq_abs, abs_neg] at h2
      have e0 : (0 : ℝ) < 2 * Real.pi := by positivity
      have e1 : |(x.1 : ℝ)| ≤ 2 * Real.pi * R := by
        have h1' : |(x.1 : ℝ)| / (2 * Real.pi) ≤ ‖latticeDualPoint x‖ := by
          have : ((1 : ℝ) * x.1 + 0 * x.2) / (2 * Real.pi) = x.1 / (2 * Real.pi) := by ring
          simpa [this, abs_div, abs_of_pos e0] using h1
        rw [div_le_iff₀ e0] at h1'
        nlinarith
      have e2 : |(x.2 : ℝ)| ≤ 2 * Real.pi * R := by
        have h2' : |(x.2 : ℝ)| / (2 * Real.pi) ≤ ‖latticeDualPoint x‖ := by
          have : ((0 : ℝ) * x.1 + 1 * x.2) / (2 * Real.pi) = x.2 / (2 * Real.pi) := by ring
          simpa [this, abs_div, abs_of_pos e0] using h2
        rw [div_le_iff₀ e0] at h2'
        nlinarith
      have c1 : x.1 ≤ ⌈2 * Real.pi * R⌉ ∧ -⌈2 * Real.pi * R⌉ ≤ x.1 := by
        have := abs_le.mp (e1.trans (Int.le_ceil _))
        constructor <;> [exact_mod_cast this.2; exact_mod_cast this.1]
      have c2 : x.2 ≤ ⌈2 * Real.pi * R⌉ ∧ -⌈2 * Real.pi * R⌉ ≤ x.2 := by
        have := abs_le.mp (e2.trans (Int.le_ceil _))
        constructor <;> [exact_mod_cast this.2; exact_mod_cast this.1]
      exact ⟨⟨c1.2, c1.1⟩, ⟨c2.2, c2.1⟩⟩
    exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub
  rw [eventually_cofinite]
  refine hfin.subset fun x hx => ?_
  simpa using hx

/-- **Riemann–Lebesgue decay of the free Green kernel.** The free Green kernel tends to `0` along
the cofinite filter of `ℤ × ℤ`. -/
theorem tendsto_freeGreenKernel_cofinite (w : LiquidHoneycombWeights) :
    Tendsto (freeGreenKernel w) cofinite (𝓝 0) := by
  have hint := freeGreenKernel_integrand_integrable w 0
  have hRL := tendsto_integral_exp_smul_cocompact (freeGreenKernelIntegrand w 0)
    (volume.prod volume : Measure (ℝ × ℝ))
  have h := (hRL.comp tendsto_latticeDualPoint_cocompact).const_smul
    ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) : ℝ)
  rw [smul_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, freeGreenKernel]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  beta_reduce
  by_cases hk : k ∈ momentumSquare
  · rw [freeGreenKernelIntegrand_of_mem w x k hk, freeGreenKernelIntegrand_of_mem w 0 k hk,
      Circle.smul_def, Real.fourierChar_apply, latticeDualPoint_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, add_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have e : 2 * Real.pi * - -((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ)) / (2 * Real.pi)) =
        k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) := by
      field_simp
    rw [e, smul_eq_mul, mul_comm, mul_comm Complex.I]
  · rw [freeGreenKernelIntegrand_of_not_mem w x k hk, freeGreenKernelIntegrand_of_not_mem w 0 k hk]
    simp

end TiltedIsing.Impl.Dimers

end
