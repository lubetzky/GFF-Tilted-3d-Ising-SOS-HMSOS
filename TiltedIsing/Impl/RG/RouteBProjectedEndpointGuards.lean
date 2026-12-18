-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps

/-! # Corrected endpoint guards at the projected Route B prices -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open scoped NNReal

/-- The degree of the corrected endpoint is controlled by the first-shell
scale. The causal constants are used through their spatial guard. -/
theorem packet8RouteBProjected_endpointGuards_of_densityEnvelope_and_scaleGuard
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {S : P188.Selection F W support} {C : JetFlowConstants}
    (hEnvelope : S.CorrectedDensityEnvelope C) {κ b : ℝ}
    (hκ : κ ≤ C.κ / 96) (hb : b * Real.sqrt (S.s.val / 2) ≤ 1) :
    ∃ (a K : P188.Pos) (r : ℝ≥0), 0 < r ∧
      P188.Along S fun _ T =>
        let s := infraredScale T.native.shell 0
        12 * κ * Real.sqrt s ≤ a.val ∧ b * Real.sqrt s ≤ 1 ∧
          P188.Corrected T a ⟨1, one_pos⟩ K r := by
  obtain ⟨_, a, K, r, hr, hRate, hAt⟩ := hEnvelope
  refine ⟨a, K, r, hr, ?_⟩
  filter_upwards [hAt] with β hAt
  intro hβ ξ i sites
  let T := P188.run S β hβ ξ i sites
  change 12 * κ * Real.sqrt (infraredScale T.native.shell 0) ≤ a.val ∧
    b * Real.sqrt (infraredScale T.native.shell 0) ≤ 1 ∧
      P188.Corrected T a ⟨1, one_pos⟩ K r
  rw [T.nativeScale_zero_eq]
  have hκ' : 12 * κ ≤ C.κ / 8 := by linarith only [hκ]
  exact ⟨(mul_le_mul_of_nonneg_right hκ' (Real.sqrt_nonneg _)).trans hRate,
    hb, hAt hβ ξ i sites⟩

/-- A corrected density envelope at the causal prices provides the
corrected source bound for Item 5 at degrees up to the causal degree
and rates up to one ninety-sixth of the causal rate. -/
theorem packet8RouteBProjected_endpointGuards_of_densityEnvelope
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {S : P188.Selection F W support} {C : JetFlowConstants}
    (hEnvelope : S.CorrectedDensityEnvelope C) {κ b : ℝ}
    (hκ : κ ≤ C.κ / 96) (hb : b ≤ C.ρ) :
    ∃ (a K : P188.Pos) (r : ℝ≥0), 0 < r ∧
      P188.Along S fun _ T =>
        let s := infraredScale T.native.shell 0
        12 * κ * Real.sqrt s ≤ a.val ∧ b * Real.sqrt s ≤ 1 ∧
          P188.Corrected T a ⟨1, one_pos⟩ K r := by
  apply packet8RouteBProjected_endpointGuards_of_densityEnvelope_and_scaleGuard hEnvelope hκ
  exact (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans hEnvelope.1

end TiltedIsing.Impl.RG.Weak51
