-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepChartBudgetsAll
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm

/-! # Cutoff selected by the first-step chart budgets -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Classical Lozenge Dimers TiltedIsing.Impl.RG

/-- The cutoff selected together with the ordinary and all-fat chart budgets. -/
noncomputable def witnessFirstStepCutoffFamily {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) (c : ℝ) (hc : 0 ≤ c)
    (dcap : ℝ) (hdcap : 0 < dcap) : RgCutoffFamily Ξ :=
  fun _ _ _ w _ => Classical.choose
    (witnessFirstStep_chartRootedBudgetsAll_radius_of_externalInputs family hparity hexistence
      w c hc dcap hdcap)

/-- The selected first-step cutoff has the prescribed weights and separated Fermi balls. -/
theorem witnessFirstStepCutoffFamily_spec {Ξ : Type} [TopologicalSpace Ξ]
    (family : TemperatureIndexedFamily Ξ) (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) (c : ℝ) (hc : 0 ≤ c)
    (dcap : ℝ) (hdcap : 0 < dcap) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    let cut := witnessFirstStepCutoffFamily family hparity hexistence c hc dcap hdcap β ξ T w y
    cut.cutoff.weights = w ∧
      6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧ cut.cutoff.d.1 ≤ dcap := by
  have h := Classical.choose_spec
    (witnessFirstStep_chartRootedBudgetsAll_radius_of_externalInputs family hparity hexistence
      w c hc dcap hdcap)
  obtain ⟨a, ρ, u, Cg, L, Kt, Kf, hw, hp, ha, ha1, hρ, hL, hu, hCg, hKt, hKf, hsep, hcap, hrest⟩ := h
  exact ⟨hw, hsep, hcap⟩

end TiltedIsing.Impl.Transfer
