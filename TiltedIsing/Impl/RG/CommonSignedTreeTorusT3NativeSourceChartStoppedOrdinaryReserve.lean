-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedErrorReserve
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Spend the cold ordinary-chart bound on half of the stopped induction
budget and choose the source allowance using uniform error ceilings. -/
theorem sourcedStopped_jointReserve_of_ordinaryPrefixCaps
    {L C sMax Λ bulkMax planarMax Aerr : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hsMax : 0 ≤ sMax) (hΛ : 0 ≤ Λ)
    (hBulkMax : 0 ≤ bulkMax) (hPlanarMax : 0 ≤ planarMax)
    (hAerr : 0 ≤ Aerr) :
    ∃ d₀ > 0, ∃ ε > 0,
      ∀ {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (Q Qplane : ℕ → FiniteVolumeJetChart Γ) (J : ℕ)
        {s d b M initialPrice bulkError planarError : ℝ},
      0 ≤ s → s ≤ sMax → 0 ≤ d → d ≤ d₀ → L * b ≤ 1 / 4 → 0 ≤ M → M ≤ ε →
      initialPrice ≤ ε → bulkError ≤ bulkMax → planarError ≤ planarMax →
      (∀ j ≤ J, max ‖Q j‖ ‖Qplane j‖ ≤ b + Aerr * d) →
      let price := max initialPrice ((2 * Λ * bulkError + planarError) * M)
      (∀ j ≤ J, L * max ‖Q j‖ ‖Qplane j‖ ≤ 1 / 2) ∧
      initialPrice ≤ price ∧ (2 * Λ * bulkError + planarError) * M ≤ price ∧
      1 / 2 + (L * s ^ 2) * (M + price * C) ≤ 1 := by
  obtain ⟨ε, hε, hReserve⟩ :=
    sourcedStopped_errorReserve_of_caps hL hC hsMax hΛ hBulkMax hPlanarMax
  let d₀ := (1 / 4 : ℝ) / (L * Aerr + 1)
  have hK : 0 ≤ L * Aerr := mul_nonneg hL hAerr
  have hDen : 0 < L * Aerr + 1 := by positivity
  refine ⟨d₀, div_pos (by norm_num) hDen, ε, hε, ?_⟩
  intro Γ _ Q Qplane J s d b M initialPrice bulkError planarError hs hsd hd hCold hb hM
    hSmall hInitial hBulkError hPlanarError hPrefix price
  have hd' : d * (L * Aerr + 1) ≤ 1 / 4 := (le_div_iff₀ hDen).mp hCold
  have he : L * (Aerr * d) ≤ 1 / 4 := calc
    _ = d * (L * Aerr) := by ring
    _ ≤ d * (L * Aerr + 1) := mul_le_mul_of_nonneg_left (by linarith) hd
    _ ≤ _ := hd'
  have hOrd j (hj : j ≤ J) : L * max ‖Q j‖ ‖Qplane j‖ ≤ 1 / 2 := calc
    _ ≤ L * (b + Aerr * d) := mul_le_mul_of_nonneg_left (hPrefix j hj) hL
    _ = L * b + L * (Aerr * d) := mul_add ..
    _ ≤ _ := by linarith
  exact ⟨hOrd, hReserve (bulkCap := 1 / 2) hs hsd le_rfl hM hSmall hInitial
    hBulkError hPlanarError⟩

end TiltedIsing.Impl.RG.Packet3
