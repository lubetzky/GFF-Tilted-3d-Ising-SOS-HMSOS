-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedReserve

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Fix the allowance from the regular error ceilings before the member.
A common price then covers the initial error and the regular forcing
within the reserve required by the stopped induction. -/
theorem sourcedStopped_errorReserve_of_caps
    {L C sMax Λ bulkMax planarMax : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hsMax : 0 ≤ sMax) (hΛ : 0 ≤ Λ)
    (hBulkMax : 0 ≤ bulkMax) (hPlanarMax : 0 ≤ planarMax) :
    ∃ ε > 0, ∀ {s bulkCap M initialPrice bulkError planarError : ℝ},
      0 ≤ s → s ≤ sMax → bulkCap ≤ 1 / 2 → 0 ≤ M → M ≤ ε →
      initialPrice ≤ ε → bulkError ≤ bulkMax → planarError ≤ planarMax →
      let force := (2 * Λ * bulkError + planarError) * M
      let price := max initialPrice force
      initialPrice ≤ price ∧ force ≤ price ∧
        bulkCap + (L * s ^ 2) * (M + price * C) ≤ 1 := by
  have hA : 0 ≤ 2 * Λ * bulkMax + planarMax :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) hBulkMax) hPlanarMax
  obtain ⟨ε, hε, hReserve⟩ := sourcedStopped_jointReserve_of_priceCaps hL hC hsMax hA
  refine ⟨ε, hε, ?_⟩
  intro s bulkCap M initialPrice bulkError planarError hs hsCap hBulk hM hMCap hInitial
    hBulkError hPlanarError force price
  have hForce : force ≤ (2 * Λ * bulkMax + planarMax) * M :=
    mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hBulkError (mul_nonneg (by norm_num) hΛ)) hPlanarError) hM
  refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
  simpa only [price, mul_one, div_one] using
    hReserve (diameterWeight := 1) (Bw := initialPrice) hs hsCap hBulk hMCap
      (by rwa [mul_one]) hForce zero_lt_one

end TiltedIsing.Impl.RG.Packet3
