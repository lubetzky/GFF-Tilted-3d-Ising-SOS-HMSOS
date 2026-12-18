-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
import Mathlib.Tactic

/-! # The engineering scale in the sampled initial degree reserve -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

/-- The engineering factor at the actual outer scale contributes a square
root of that scale per field. Rescaling the degree weight in the
aggregate estimate retains this factor (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_sampledEndpointNorm_le_of_scaledDegree
    [LinearOrder FieldOccurrence]
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (η : ℝ) (a c : {x : ℝ // 0 < x}) (hs₁ : s.val ≤ 1)
    (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserve : 4 / ε.val * Real.sqrt s.val ≤ c.val) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
        anchoredKernelNorm K a c := by
  let u := Real.sqrt s.val
  have hu : 0 < u := Real.sqrt_pos.2 s.property
  have hc : 0 < c.val / u := div_pos c.property hu
  have hcost := initialEndpoint_aggregateCost_le ε 1 η (c.val / u)
    zero_lt_one le_rfl hη hc ((le_div_iff₀ hu).2 hreserve)
  have hscale : initialEndpoint_aggregateCost ε s.val η c.val =
      ENNReal.ofReal (s.val ^ 2)⁻¹ * initialEndpoint_aggregateCost ε 1 η (c.val / u) := by
    unfold initialEndpoint_aggregateCost
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    have hn : Real.rpow s.val ((n : ℝ) / 2 - 2) = u ^ n * (s.val ^ 2)⁻¹ := by
      simp only [Real.rpow_eq_pow]
      rw [Real.rpow_sub s.property, Real.rpow_two, div_eq_mul_inv]
      rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * (n : ℝ) by ring,
        Real.rpow_mul s.property.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [← ENNReal.ofReal_mul (by positivity), hn]
    simp only [Real.rpow_eq_pow, Real.one_rpow, mul_one, div_pow]
    have hcn : c.val ^ n ≠ 0 := pow_ne_zero _ c.property.ne'
    have hun : u ^ n ≠ 0 := pow_ne_zero _ hu.ne'
    congr 1
    field_simp [hcn, hun]
  refine (initialEndpoint_aggregateNorm_le K p ε s κ η a c hs₁ hη hmargin).trans ?_
  rw [hscale]
  apply mul_le_mul' _ le_rfl
  refine (mul_le_mul' le_rfl hcost).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [one_pow, inv_one, mul_one]
  ring

end TiltedIsing.Impl.Transfer
