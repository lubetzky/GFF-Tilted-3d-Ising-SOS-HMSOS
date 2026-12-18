-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedWindowKernel
public import TiltedIsing.Impl.RG.FirstParametersCutoff
import Mathlib.Tactic

/-! # The source-location Taylor norm of the first integration

Source nodes `thm:bulk-first-step#source-marked` and
`eq:source-marked-norm`, Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`].
Only the frozen honeycomb-parity and free-liquid inputs are assumed.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The full physical source Taylor norm has the claimed uniform
C(delta_beta+rho) bound, including scalar terms with nonzero source
multi-index. The extensive unmarked scalar is excluded by the anchor.
Cutoff radius bounds ensure a nonvacuous parameter prefix. -/
theorem bulkFirstStepSourceMarkedNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
      ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
        firstBulkSourceMarkedNorm
          (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L T D ζ.toFun d sites window) a c ρ ≤
          ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+(ρ : ℝ))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    firstBulkMarkedTaylorBounds_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,K,C₀,c₁,hR,hR₁,hK,hC₀,hc₁,hbounds⟩ := hnode D hw hD hprofile
  let C := 1+C₀+K
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hCC : C₀ ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist ρ hρR J sites window
  let e := Real.exp (-c₁*Real.rpow β (2/5))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hδ : C₀*e ≤ C*(C*e) := by
    calc
      _ ≤ C*e := mul_le_mul_of_nonneg_right hCC he
      _ = 1*(C*e) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by positivity)
  have hbudget : C₀*e+K*(ρ : ℝ) ≤ C*(C*e+(ρ : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hKC ρ.property]
  apply le_trans _ (ENNReal.ofReal_le_ofReal hbudget)
  apply firstBulkWindowTaylorKernel_bound_of_marked _ _ L T D ζ.toFun d sites window a c ρ
  intro n root
  have heout : (fun j => ((firstTreeWindowOutput sites n j).1,
      firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  have hout : Function.Injective (fun j => ((firstTreeWindowOutput sites n j).1,
      firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) := by
    rw [heout]
    exact firstTreeWindowOutput_injective sites n
  have hh := hβbounds hβ ξ hξ Q twist htwist (ρ : ℝ) ρ.property hρR J n
    (firstTreeWindowSite sites n) (sites.injective.comp Fin.val_injective)
    (fun j => (firstTreeWindowOutput sites n j).1) hout root
  simpa only [heout] using hh

/-- The display eq. (5.10) [`eq:source-marked-norm`], in the
same coefficient convention as the source-marked proof step. -/
theorem sourceMarkedNormNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
      ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
        firstBulkSourceMarkedNorm
          (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L T D ζ.toFun d sites window) a c ρ ≤
          ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+(ρ : ℝ))) :=
  bulkFirstStepSourceMarkedNode_of_externalInputs hexistence hparity w F ζ c

/-- Instantiate the node on the compiled compatible cutoff at the
chosen radius, ruling out an empty universal cutoff clause. -/
theorem bulkFirstStepSourceMarkedNode_nonvacuous_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.1 = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
      ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
        firstBulkSourceMarkedNorm
          (firstBulkWindowTaylorKernel (firstSourceFiniteInputMap J)
            (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
            L T D firstParametersProfile.toFun d sites window) a c ρ ≤
          ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+(ρ : ℝ))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepSourceMarkedNode_of_externalInputs hexistence hparity w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG
