-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import Mathlib.Tactic

/-! # Uniform ultraviolet Taylor data at the common moving cutoff -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Lozenge Filter
open scoped ENNReal NNReal

/-- The two ultraviolet clauses of the physical Taylor inputs follow
from the compact-uniform marked first integration. All three Taylor
constants precede the temperature, weight, chart, packing and source
set. At the matched member take the common scale to be its fixed
outer cutoff (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem movingFirstStepBulkKernel_ultravioletTaylor_slice_uniform_of_inputs_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {Cf : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (Cf i)) (F : TemperatureIndexedFamily Ξ)
    {P₀ d G E a₀ M R s : ℝ} (hs : 0 < s)
    (h : CoefficientRgFirstStepSpatialUniformInputs Cf
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M R) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ i (y : α i) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        let w := movingFirstStepBulkKernel Q (K i) L T sites y
        (∀ J, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
          (coefficientRgFirstStepUltravioletSource w J) p 0 (ENNReal.ofReal r₀)) ∧
        ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
          ‖coefficientRgSourceTupleReadout (coefficientRgFirstStepUltravioletSource w) e‖ ≤
            C ^ m * Real.exp (-c * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) := by
  obtain ⟨a, ρ, B, hρ, hB, hNorm⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  have hρR : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  refine ⟨max 1 B.toReal * (ρ : ℝ)⁻¹, a.val / Real.sqrt s, ρ,
    mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (inv_pos.mpr hρR),
    div_pos a.property (Real.sqrt_pos.2 hs), hρR, ?_⟩
  filter_upwards [hNorm] with β hβNorm
  intro hβ ξ hξ Q i y L T sites w
  have hw := hβNorm hβ ξ hξ Q i y L T sites
  refine ⟨coefficientRgUltraviolet_hasPowerSeries_of_markedNorm w a ⟨1, one_pos⟩ ρ hρ
    (hw.trans_lt hB), ?_⟩
  intro m e
  exact coefficientRgUltraviolet_tuple_scaled_le_of_markedNorm w a ⟨1, one_pos⟩ ρ hρ
    (by rw [ENNReal.ofReal_toReal hB.ne]; exact hw) hs e

end TiltedIsing.Impl.RG

end
