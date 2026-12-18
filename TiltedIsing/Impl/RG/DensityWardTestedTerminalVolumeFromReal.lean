-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexShellFromTerminals
import TiltedIsing.Impl.RG.DensityWardComplexVolumeFromReal

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The real volume limit at each stop determines the complex tested terminal
on the half disc. The finite terminals are evaluated in the inverse chart of
the selected physical profiles, with the same half-rate budget at every stop. -/
theorem testedWardTerminalVolume_halfDisc_of_realLimits
    (D : AdaptedInfraredCutoffData) (w₁ w₂ : ℤˣ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ) {R s M : ℝ} (hR : 0 < R) (hs : 0 < s) (hM : 0 ≤ M)
    (realTerminal : ℕ → ℝ → ℂ) :
    let P := packet7C3Parameters D
    let a₁ L := packet7C3WardPeriodizedFourier D L (J₁ ∘ P.chartInv)
    let a₂ L := packet7C3WardPeriodizedFourier D L (J₂ ∘ P.chartInv)
    let T L j g := packet7C3WardTestedTerminalScalar D g L w₁ w₂ (a₁ L) (a₂ L) j
    (∀ j, ∀ᶠ L : ℝ in atTop, AnalyticOnNhd ℂ (T L j) (ball 0 R) ∧
      ∀ g ∈ ball (0 : ℂ) R, ‖T L j g‖ ≤ M * decay (1/2)^j) →
    (∀ j (t : ℝ), |t| < s → Tendsto (fun L => T L j t) atTop (𝓝 (realTerminal j t))) →
    ∃ terminal : ℕ → ℂ → ℂ,
      (∀ g ∈ ball (0 : ℂ) (R/2), ∀ j, Tendsto (fun L => T L j g) atTop (𝓝 (terminal j g))) ∧
      (∀ g ∈ ball (0 : ℂ) (R/2), ∀ j, ∀ᶠ L : ℝ in atTop,
        ‖T L j g‖ ≤ M * decay (1/2)^j) ∧
      (∀ j, AnalyticOnNhd ℂ (terminal j) (ball 0 (R/2))) := by
  intro P a₁ a₂ T hFinite hReal
  have hLimits j :=
    complexVolumeLimit_of_realLimits_and_eventually_boundedAnalytic hR hs
      (mul_nonneg hM (pow_nonneg (decay_pos _).le j)) (fun L => T L j) (realTerminal j)
      (hFinite j) (hReal j)
  choose terminal hAnalytic hLimit using hLimits
  exact ⟨terminal, fun g hg j => hLimit j g hg, fun g hg j =>
    (hFinite j).mono fun _ hL => hL.2 g (ball_subset_ball (half_le_self hR.le) hg), hAnalytic⟩

end TiltedIsing.Impl.Reference.Packet7R1
