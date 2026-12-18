-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorTunedLogDisplacement
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Tactic

/-! # Uniform displacement of tuned weights on compact density sets -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology Transfer

/-- One positive ratio margin applies on an open neighborhood of a
compact density set. The neighborhood accommodates the moving exact
count densities (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgFreeWeightRatios_uniform_of_isCompact
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∃ V : Set OpenDensitySimplex, IsOpen V ∧ K ⊆ V ∧
      ∀ ρ ∈ V, 2 * m ≤ freeWeights ρ 1 / freeWeights ρ 0 ∧
        2 * m ≤ freeWeights ρ 2 / freeWeights ρ 0 := by
  let ratio (i : Fin 3) (ρ : OpenDensitySimplex) := freeWeights ρ i / freeWeights ρ 0
  have hc (i : Fin 3) : Continuous (ratio i) :=
    (continuous_freeWeights i).div (continuous_freeWeights 0)
      (fun ρ => (freeWeights_positive ρ 0).ne')
  let f (ρ : OpenDensitySimplex) := min (ratio 1 ρ) (ratio 2 ρ)
  have hf : Continuous f := (hc 1).min (hc 2)
  have hpos (ρ : OpenDensitySimplex) : 0 < f ρ :=
    lt_min (div_pos (freeWeights_positive ρ 1) (freeWeights_positive ρ 0))
      (div_pos (freeWeights_positive ρ 2) (freeWeights_positive ρ 0))
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' hf.continuousOn (fun ρ _ => hpos ρ)
  refine ⟨b / 4, by positivity, {ρ | b / 2 < f ρ}, isOpen_lt continuous_const hf, ?_, ?_⟩
  · intro ρ hρ
    change b / 2 < f ρ
    linarith [hbound ρ hρ]
  · intro ρ hρ
    change b / 2 < f ρ at hρ
    constructor
    · exact (show 2 * (b / 4) ≤ f ρ by linarith).trans (min_le_left _ _)
    · exact (show 2 * (b / 4) ≤ f ρ by linarith).trans (min_le_right _ _)

/-- Compact-uniform conversion from the fixed-zero tuning budget to the
log-coordinate budget. The constant applies eventually to every
approximating density sequence, and is chosen before that sequence
(Theorem 5.44 [`thm:fixed-sector-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgTunedLogWeightBudget_of_isCompact
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧
      ∀ {ι : Type} {l : Filter ι} {ρ : ι → OpenDensitySimplex} {ρ₀ : OpenDensitySimplex},
        ρ₀ ∈ K → Tendsto ρ l (𝓝 ρ₀) →
        ∀ (w : ι → LiquidHoneycombWeights) (d : ℝ), d ≤ m →
          (∀ᶠ k in l, coefficientRgLiquidWeightRatioDistance (w k) (ρ k) ≤ d) →
          ∀ᶠ k in l, ‖coefficientRgLogLiquidCoordinates (w k) -
            coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights (ρ k))‖ ≤
              2 * (d / m) := by
  obtain ⟨m, hm, V, hV, hKV, hmargin⟩ :=
    coefficientRgFreeWeightRatios_uniform_of_isCompact K hK
  refine ⟨m, hm, ?_⟩
  intro ι l ρ ρ₀ hρ₀ hρ w d hd hbudget
  filter_upwards [hρ.eventually (hV.mem_nhds (hKV hρ₀)), hbudget] with k hk hdk
  obtain ⟨h₁, h₂⟩ := hmargin (ρ k) hk
  exact (coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance
    (w k) (ρ k) hm h₁ h₂ (hdk.trans hd)).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdk hm.le) (by norm_num))

end TiltedIsing.Impl.RG
