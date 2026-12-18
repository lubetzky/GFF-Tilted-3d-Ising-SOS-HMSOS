-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexShellFromTerminals

public section

open Filter Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem shell_hasSum_of_terminalBound
    (value uv : ℂ) (shell : ℕ → ℂ) (M : ℝ) :
    let q := decay (1/2)
    let tail H := value - uv - ∑ j ∈ Finset.range H, shell j
    (∀ H, ‖tail H‖ ≤ M * q^H) → HasSum shell (value - uv) := by
  intro q tail hTailBound
  have hq₀ : 0 ≤ q := (decay_pos _).le
  have hq₁ : q < 1 := decay_lt_one (by norm_num)
  have hDiff (j : ℕ) : shell j = tail j - tail (j+1) := by
    dsimp only [tail]
    rw [Finset.sum_range_succ]
    abel
  have hSum : Summable (fun j => ‖shell j‖) := by
    refine ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (M + M*q)).of_nonneg_of_le
      (fun j => norm_nonneg _) (fun j => ?_)
    rw [hDiff j]
    calc
      _ ≤ ‖tail j‖ + ‖tail (j+1)‖ := norm_sub_le _ _
      _ ≤ M * q^j + M * q^(j+1) := add_le_add (hTailBound j) (hTailBound (j+1))
      _ = (M + M*q) * q^j := by rw [pow_succ]; ring
  have hRate : Tendsto (fun H : ℕ => M * q^H) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul M
  have hTail : Tendsto tail atTop (𝓝 0) := squeeze_zero_norm hTailBound hRate
  have hPartial := (tendsto_const_nhds (x := value - uv)).sub hTail
  have hPrefix (H : ℕ) : value - uv - tail H = ∑ j ∈ Finset.range H, shell j := by
    dsimp only [tail]
    abel
  have hLimit : Tendsto (fun H => ∑ j ∈ Finset.range H, shell j) atTop (𝓝 (value - uv)) := by
    simpa only [hPrefix, sub_zero] using hPartial
  have hSummable : Summable shell := hSum.of_norm
  have hEq : (∑' j, shell j) = value - uv :=
    tendsto_nhds_unique hSummable.hasSum.tendsto_sum_nat hLimit
  rw [← hEq]
  exact hSummable.hasSum

/-- A geometric bound for the real tested terminal removes the terminal
from the tested plane prefix. The same fixed-stop volume comparison
identifies the sum of the signed plane shell tests. -/
theorem testedWardRealShell_hasSum_of_fixedStopVolumes
    (D : AdaptedInfraredCutoffData) (g : ℝ) (w₁ w₂ : ℤˣ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ) (value uv : ℂ) (shell : ℕ → ℂ) (M : ℝ) :
    let a₁ L := packet7C3WardPeriodizedFourier D L J₁
    let a₂ L := packet7C3WardPeriodizedFourier D L J₂
    let T L j := packet7C3WardTestedTerminalScalar D g L w₁ w₂ (a₁ L) (a₂ L) j
    (∀ H, Tendsto (fun L : Ici (1 : ℝ) => T L.val H) atTop
      (𝓝 (value - uv - ∑ j ∈ Finset.range H, shell j))) →
    (∀ H, ∀ᶠ L : ℝ in atTop, ‖T L H‖ ≤ M * decay (1/2)^H) →
    HasSum shell (value - uv) := by
  intro a₁ a₂ T hVolume hPrice
  apply shell_hasSum_of_terminalBound value uv shell M
  intro H
  have hVL : Tendsto (fun L : ℝ => T L H) atTop
      (𝓝 (value - uv - ∑ j ∈ Finset.range H, shell j)) :=
    (tendsto_comp_val_Ici_atTop (a := (1 : ℝ)) (f := fun L => T L H)).mp (hVolume H)
  exact le_of_tendsto hVL.norm (hPrice H)

end TiltedIsing.Impl.Reference.Packet7R1
