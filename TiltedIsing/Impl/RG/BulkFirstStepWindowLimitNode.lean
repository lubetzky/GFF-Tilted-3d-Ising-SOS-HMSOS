-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepZeroSource
public import TiltedIsing.Impl.RG.BulkFirstStepWindowConvergence
import Mathlib.Tactic

/-! # The anchored window-limit node

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Window convergence is at each fixed root. At zero
source the actual unrestricted kernel is translation covariant, with
its exterior ordering transported along with the physical sites.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Dimers
open Lozenge Grassmann

/-- Translation covariance of the actual zero-source unrestricted
kernel (the proof of Theorem 5.13 [`thm:bulk-first-step`]), with the output order transported by translation. -/
def FirstBulkZeroSourceTranslationAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ) : Prop :=
  ∀ (sites : ℕ ≃ HexCoord) (z : HexCoord) (S : Finset FieldOccurrence),
    let input := firstSourceFiniteInputMap ∅
    let coefficient := firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ input
    firstSourceEffectiveKernel input coefficient L T D ζ radius
      (firstBulkSitesTranslation z sites) (S.image (firstBulkFieldTranslation z)) =
      firstSourceEffectiveKernel input coefficient L T D ζ radius sites S

/-- The covariance clause is derived from the actual admissible
coefficients and the original Gaussian kernels, without a smallness
premise. -/
theorem firstBulkZeroSourceTranslationAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ) :
    FirstBulkZeroSourceTranslationAt Q L T D twist ζ radius := by
  intro sites z S
  dsimp only
  rw [firstBulkZeroSourceEffectiveKernel_eq,firstBulkZeroSourceEffectiveKernel_eq]
  exact firstBulkSourceEffectiveKernel_translate Q L L T T D twist ζ radius sites z S

/-- `thm:bulk-first-step#window-limit`, the proof of Theorem 5.13 [`thm:bulk-first-step`].
The absolute source estimates give the actual anchored window limit;
the zero-source covariance is the signed kernel equality proved above.
Only the frozen honeycomb-parity and free-liquid inputs are assumed. -/
theorem bulkFirstStepWindowLimitNode_of_externalInputs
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
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ
          (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
        FirstBulkWindowConvergenceAt Q L T D ζ.toFun d c a ρ twist ∧
        FirstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepSourceUniformityNode_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist ρ hρ hρR
  have hs := (hβbounds hβ ξ hξ Q twist htwist ρ hρ hρR).1
  exact ⟨hs,firstBulkWindowConvergenceAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _
    ENNReal.ofReal_ne_top twist hs,
    firstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d⟩

theorem bulkFirstStepWindowLimitNode_nonvacuous_of_externalInputs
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
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
        FirstSourcesAt Q L T D firstParametersProfile.toFun d c a ρ
          (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
        FirstBulkWindowConvergenceAt Q L T D firstParametersProfile.toFun d c a ρ twist ∧
        FirstBulkZeroSourceTranslationAt Q L T D twist firstParametersProfile.toFun d := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepWindowLimitNode_of_externalInputs hexistence hparity w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG
