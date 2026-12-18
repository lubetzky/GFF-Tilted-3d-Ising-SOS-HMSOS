-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement

import Mathlib.Tactic

/-! # Scale ceiling for a fixed Item 5 degree price -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3

/-- A degree fixed before selection determines a positive scale ceiling. -/
@[expose] noncomputable def packet8RouteBItem5DegreeScaleCap (b : P188.Pos) : P188.Pos :=
  ⟨2 / b.val ^ 2, div_pos (by norm_num) (pow_pos b.property 2)⟩

/-- Every nonnegative scale below the ceiling satisfies the degree guard. -/
theorem packet8RouteBItem5DegreeScaleCap_guard (b : P188.Pos) {s : ℝ}
    (hs : 0 ≤ s) (hcap : s ≤ (packet8RouteBItem5DegreeScaleCap b).val) :
    b.val * Real.sqrt (s / 2) ≤ 1 := by
  have hb : 0 < b.val := b.property
  have hsq : (Real.sqrt (s / 2)) ^ 2 = s / 2 := Real.sq_sqrt (by positivity)
  have hbound : s * b.val ^ 2 ≤ 2 := by
    have h := (le_div_iff₀ (pow_pos hb 2)).mp hcap
    simpa [packet8RouteBItem5DegreeScaleCap] using h
  have hnonneg : 0 ≤ b.val * Real.sqrt (s / 2) := by positivity
  nlinarith [sq_nonneg (b.val * Real.sqrt (s / 2) - 1),
    mul_nonneg (show 0 ≤ b.val ^ 2 by positivity) (show 0 ≤ s by positivity)]

/-- The ceiling is fixed with the price, uniformly over all smaller scales. -/
theorem packet8RouteBItem5Degree_exists_scaleCap (b : P188.Pos) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, s ≤ S → b.val * Real.sqrt (s / 2) ≤ 1 := by
  refine ⟨(packet8RouteBItem5DegreeScaleCap b).val,
    (packet8RouteBItem5DegreeScaleCap b).property, ?_⟩
  intro s hs
  by_cases h : 0 ≤ s
  · exact packet8RouteBItem5DegreeScaleCap_guard b h hs
  · have hs' : s / 2 ≤ 0 := by linarith
    simp [Real.sqrt_eq_zero_of_nonpos hs']

/-- The guard on the actual selection follows from its scale projection. -/
theorem packet8RouteBItem5DegreeScaleCap_selection {F : Family}
    {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) (b : P188.Pos)
    (hcap : S.s.val ≤ (packet8RouteBItem5DegreeScaleCap b).val) :
    b.val * Real.sqrt (S.s.val / 2) ≤ 1 :=
  packet8RouteBItem5DegreeScaleCap_guard b S.s.property.le hcap

end TiltedIsing.Impl.RG.Weak51
