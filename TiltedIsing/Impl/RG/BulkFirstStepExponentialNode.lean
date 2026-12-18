-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepWindowConvergence
import Mathlib.Tactic

/-! # The first-integration exponential identity

`eq:bulk-first-step`, Theorem 5.13 [`thm:bulk-first-step`]. The finite-window fast Gaussian
exponential is the independently defined original insertion, and the
right side is the convergent connected logarithm split into its scalar
and its constant-free remaining potential. The matching/gauge recovery
after integrating remaining fields is a separate source node.
-/

@[expose] public section
open Classical Filter
open scoped Topology ENNReal
namespace TiltedIsing.Impl.RG
open Dimers

/-- The finite-window coordinate coefficients have the actual external
field-degree scaling, including the restriction of every input support. -/
theorem firstBulkWindowCoefficient_scale {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (window : Finset Lozenge.HexVertex) (i : FirstTreeInputTupleIndex P)
    (U : Finset (Fin (2*d))) :
    firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U =
      (c : ℂ)^U.card *
        firstSourceCombinedWindowCoefficient L T D ζ radius 1 site input coefficient window i U := by
  unfold firstSourceCombinedWindowCoefficient
  split_ifs
  · simp only [← firstSourceCombinedSeriesTerm_coordinate]
    exact firstSourceCombinedSeriesTerm_scale_coordinate input coefficient L T D ζ radius c site i U
  · simp only [mul_zero]

/-- Absolute coordinate convergence at any positive field-degree weight
implies the Gaussian identity for the unscaled physical remaining field. -/
theorem firstBulkFastIdentityAt_unscaled_of_firstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ)
    (C : ℝ≥0∞) (twist : Fin 3 → ℂ)
    (h : FirstSourcesAt Q L T D ζ radius c a R C twist) :
    FirstBulkFastIdentityAt Q L T D ζ radius 1 R twist := by
  intro J A Afree hA hfree dout site hinj window
  apply firstBulkWindowGaussian_identity_of_summable L T D ζ radius 1 site J _ window
  intro U
  have hs := ((h.1.1 J A Afree hA hfree).2 dout site hinj
    (firstSourceInteractionBoundingWindow L T J window)).2.1 U
  have hc : (c.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt c.property)
  apply (summable_mul_left_iff (norm_ne_zero_iff.mpr (pow_ne_zero U.card hc))).mp
  simpa only [firstBulkWindowCoefficient_scale (firstSourceFiniteInputMap J)
    (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
    L T D ζ radius c.val site (firstSourceInteractionBoundingWindow L T J window),norm_mul] using hs

/-- `eq:bulk-first-step` on the source polydisc, with the connected
analytic branch and zero constant term. Conditional exactly on
the honeycomb-parity and free-liquid inputs. -/
theorem bulkFirstStepExponentialNode_of_externalInputs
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
        FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    firstBulkWindowConvergence_gaussian_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ := hnode D hw hD hprofile
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist ρ hρ hρR
  have h := hβbounds hβ ξ hξ Q twist htwist ρ hρ hρR
  exact ⟨h.1,firstBulkFastIdentityAt_unscaled_of_firstSourcesAt
    Q L T D ζ.toFun d c a ρ _ twist h.1⟩

/-- Instantiation with the compiled profile and a cutoff at the chosen radius. -/
theorem bulkFirstStepExponentialNode_nonvacuous_of_externalInputs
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
        FirstBulkFastIdentityAt Q L T D firstParametersProfile.toFun d 1 ρ twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepExponentialNode_of_externalInputs hexistence hparity w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG
