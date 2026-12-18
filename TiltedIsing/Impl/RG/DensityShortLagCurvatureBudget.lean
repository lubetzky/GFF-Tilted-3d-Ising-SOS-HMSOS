-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagUnitBudget

/-! # Pure-curvature budget for the unit comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open scoped ENNReal

/-- On the physical and linear-pairing runs, the relative pairing pays
the entire source-free difference budget when the ordinary input and
local histories agree. -/
theorem withoutSources_differenceBudget_of_pureCurvature
    {D : KernelChart} (Z Y : Item5PrescribedExpansion D)
    {κ b ρ c₁ cΓ M : ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hOrd : Z.ordinary = Y.ordinary)
    (hHist : Z.history = Y.history) (hOut : Z.outgoing = Y.outgoing)
    (hPair : ∀ t ≤ J, 0 ≤ a t ∧ Z.RelativePairing Y t κ c₁ cΓ M (a t)) :
    Z.withoutSources.DifferenceBudget Y.withoutSources κ b ρ c₁ cΓ M 0 0 a J := by
  apply Z.withoutSources_differenceBudget_of_ordinary Y le_rfl
  · rw [hOrd]
    simp [wickJoinedNormAt, JetKernel.add, JetKernel.smul]
  · intro t ht
    simpa only [hHist, hOut, sub_self, norm_zero, add_zero] using And.intro (hPair t ht).1 (hPair t ht).1
  · exact fun t ht => (hPair t ht).2

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
