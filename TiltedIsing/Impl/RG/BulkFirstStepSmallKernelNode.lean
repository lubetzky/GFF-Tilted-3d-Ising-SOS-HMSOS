-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepKernelSummation
import Mathlib.Tactic

/-! # The zero-source small-kernel display

`eq:bulk-small-kernel`, Theorem 5.13 [`thm:bulk-first-step`]. The bound is for the actual
finite-input-window connected coefficients on global output supports.
The positive spatial and field-degree weights are included in
`anchoredKernelNorm`; its supremum is over all physical output roots.
-/

@[expose] public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Dimers
open Lozenge

/-- `eq:bulk-small-kernel` with the explicit stretched-exponential rate,
conditional on the honeycomb-parity and free-liquid inputs. -/
theorem bulkFirstStepSmallKernelNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
        ∀ (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
          anchoredKernelNorm
            (firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap ∅)
              (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
              L T D ζ.toFun d sites window) a c ≤
            ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepKernelSummationNode_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,C,c₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  refine ⟨L,T,a,C,c₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist sites window
  exact (hβbounds hβ ξ hξ Q twist htwist).2 ∅ 0 0
    (by intro e; simp) (by intro e he; simp at he) sites window

/-- The actual compiled cutoff realizes the returned radius. -/
theorem bulkFirstStepSmallKernelNode_nonvacuous_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.1 = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
        ∀ (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
          anchoredKernelNorm
            (firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap ∅)
              (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
              L T D firstParametersProfile.toFun d sites window) a c ≤
            ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepSmallKernelNode_of_externalInputs hexistence hparity w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG
