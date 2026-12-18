-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonFixedOrdinaryPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonPreparedPrefixEarlyRate

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51

/-- The initialized callback uses a fixed ordinary mass ceiling and a
single sourced error prefactor. Choose both prices at the exact coefficient
of the prepared prefix, before any finite support or frame. -/
theorem s8Stopped_comparisonFramePrices_of_prefixConstants
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {L Λ Cp cg factor sMax b Aord Aerr bulkError d₀ ε Lp Bprefix : ℝ}
    (hΛ : 0 ≤ Λ) (hΛL : Λ ≤ L) (hCp : 0 ≤ Cp) (hcg : 0 < cg) (hFactor : 0 ≤ factor)
    (hb : 0 < b) (hbL : L * b ≤ 1 / 8) (hBulk : 0 < bulkError)
    (hd₀ : 0 < d₀) (hε : 0 < ε) (hBprefix : 0 ≤ Bprefix) :
    ∃ M Berr : ℝ, 0 < M ∧ M ≤ ε ∧
      Berr = max M ((2 * Λ * bulkError + Lp) * M) * Bprefix ∧
      0 ≤ Berr ∧ 2 * (M + Berr) < Real.pi ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ sMax →
        Λ * b + ((Cp / cg) * factor) * s ^ 2 * M ≤ 1 ∧
        L * (2 * b) + L * s ^ 2 * (M + Berr) ≤ 1 / 2) ∧
      ∀ᶠ β : ℝ in atTop,
        let d := coefficientRgMovingScale S.Cd S.cd β
        0 ≤ d ∧ d ≤ d₀ ∧ Aord * d ≤ b ∧ Aerr * d ≤ min b bulkError := by
  have hF' : 0 ≤ (Cp / cg) * factor := mul_nonneg (div_nonneg hCp hcg.le) hFactor
  obtain ⟨M, Berr, hM, hMε, hErr, hErrNonneg, hArea, hBudget, hCold⟩ :=
    s8Stopped_comparisonPrices_of_fixedOrdinaryCeiling S (factor := (Cp / cg) * factor)
      (sMax := sMax) (Aord := Aord) (Aerr := Aerr) (Lp := Lp)
      hΛ hΛL hF' hb hbL hBulk hd₀ hε hBprefix
  refine ⟨M, Berr, hM, hMε, ?_, hErrNonneg, hArea, hBudget, hCold⟩
  have hMax := max_mul_of_nonneg (1 : ℝ) (2 * Λ * bulkError + Lp) hM.le
  rw [one_mul] at hMax
  rw [← hMax, mul_comm _ M]
  simpa only [mul_assoc] using hErr

end TiltedIsing.Impl.RG.Packet3
