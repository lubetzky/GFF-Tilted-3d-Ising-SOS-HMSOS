-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceScalar
public import TiltedIsing.Impl.RG.BulkFirstStepWindowKernels
public import TiltedIsing.Impl.RG.FirstParametersCutoff
import Mathlib.Tactic

/-! # Uniform bulk source polydisc: the source node

Source `thm:bulk-first-step#source-uniformity`, the proof of Theorem 5.13 [`thm:bulk-first-step`].
The same positive constant is used in the rate and the source bounds.
The actual scalar is linked to these bounds by
`firstBulkWindowConstant_sourceCardinality_bound`.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- The finite physical-input-window kernel has the same positive
anchored norm budget as the global kernel, eq. (5.8) [`eq:bulk-small-kernel`]. -/
def FirstBulkSourceWindowNormAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (c a : {x : ℝ // 0 < x})
    (ρ : ℝ) (C : ℝ≥0∞) (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ ρ) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ) →
    ∀ (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
      anchoredKernelNorm (firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap J)
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
        L T D ζ d sites window) a c ≤ C

/-- Restriction to an actual input window preserves the global
absolute cumulant bound, with no new volume factor. -/
theorem firstBulkSourceWindowNormAt_of_firstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (c a : {x : ℝ // 0 < x})
    (ρ : ℝ) (C : ℝ≥0∞) (twist : Fin 3 → ℂ)
    (h : FirstSourcesAt Q L T D ζ d c a ρ C twist) :
    FirstBulkSourceWindowNormAt Q L T D ζ d c a ρ C twist := by
  intro J A Afree hA hfree sites window
  exact firstBulkRestrictedKernel_norm_le_of_absolute_bound _ _ a c C
    ((h.1.1 J A Afree hA hfree).1 sites).1 window

set_option backward.isDefEq.respectTransparency false in
/-- Increasing the two finite budgets preserves the actual
source-cardinality bound. This does not alter any cumulant. -/
theorem firstBulkSourceCardinalityAt_mono_budget
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d c ρ δ K δ' K' : ℝ) (twist : Fin 3 → ℂ)
    (hρ : 0 ≤ ρ) (hδ : δ ≤ δ') (hK : K ≤ K')
    (h : FirstBulkSourceCardinalityAt Q L T D ζ d c ρ δ K twist) :
    FirstBulkSourceCardinalityAt Q L T D ζ d c ρ δ' K' twist := by
  intro J A Afree hA hfree dout site hinj window
  exact (h J A Afree hA hfree dout site hinj window).trans (add_le_add
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hδ))
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hρ))))

set_option backward.isDefEq.respectTransparency false in
/-- `thm:bulk-first-step#source-uniformity` (the proof of Theorem 5.13 [`thm:bulk-first-step`]).
On every closed source polydisc up to one fixed positive radius, the
actual kernel has budget C(delta_beta+rho), and the actual scalar has
budget C delta_beta |Omega| + C rho |F|, with delta_beta = C exp(-c1 beta^(2/5)).
Only the honeycomb-parity and free-liquid inputs are assumed. -/
theorem bulkFirstStepSourceUniformityNode_of_externalInputs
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
        FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a ρ
          (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
        FirstBulkSourceCardinalityAt Q L T D ζ.toFun d c.val ρ
          (C*(C*Real.exp (-c₁*Real.rpow β (2/5)))) C twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    firstBulkSourceUniformityBounds_of_externalInputs hexistence hparity w F ζ c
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
  intro hβ ξ hξ Q twist htwist ρ hρ hρR
  obtain ⟨hs,hcard⟩ := hβbounds hβ ξ hξ Q twist htwist ρ hρ hρR
  let e := Real.exp (-c₁*Real.rpow β (2/5))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hCE : 0 ≤ C*e := mul_nonneg hC.le he
  have hδ : C₀*e ≤ C*(C*e) := by
    calc
      _ ≤ C*e := mul_le_mul_of_nonneg_right hCC he
      _ = 1*(C*e) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hCE
  have hbudget : C₀*e+K*ρ ≤ C*(C*e+ρ) := by
    calc
      _ ≤ C*(C*e)+C*ρ := add_le_add hδ (mul_le_mul_of_nonneg_right hKC hρ)
      _ = _ := (mul_add _ _ _).symm
  have hS := firstSourcesAt_mono_bound Q L T D ζ.toFun d c a ρ _ _ twist
    (ENNReal.ofReal_le_ofReal hbudget) hs
  exact ⟨hS,firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ _ hS,
    firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val ρ _ _ _ _ twist
      hρ hδ hKC hcard⟩

/-- The source-uniformity node applies to a compiled cutoff with the
chosen small radius and its actual Gevrey profile. -/
theorem bulkFirstStepSourceUniformityNode_nonvacuous_of_externalInputs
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
        FirstBulkSourceWindowNormAt Q L T D firstParametersProfile.toFun d c a ρ
          (ENNReal.ofReal (C*(C*Real.exp (-c₁*Real.rpow β (2/5))+ρ))) twist ∧
        FirstBulkSourceCardinalityAt Q L T D firstParametersProfile.toFun d c.val ρ
          (C*(C*Real.exp (-c₁*Real.rpow β (2/5)))) C twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepSourceUniformityNode_of_externalInputs hexistence hparity w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG
