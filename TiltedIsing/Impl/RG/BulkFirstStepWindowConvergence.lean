-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepInteractionIdentity

public import TiltedIsing.Impl.RG.BulkFirstStepSourceUniformityNode
import Mathlib.Tactic

/-! # Actual window limits and Gaussian identities on one source polydisc

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The finite-window connected coefficients are eventually
their unrestricted values, and their sums converge at each fixed root
with the actual weighted anchored sum. The same parameter choice supplies
the fast Gaussian exponential identity, including its scalar and the
absence of a scalar term in the effective potential.

This module does not assert zero-source translation covariance or the
remaining-field/gauge identification of the proof of Theorem 5.13 [`thm:bulk-first-step`].
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- Every fixed original tuple eventually has its unrestricted
coefficient. The cutoff is only on its actual finite input footprint,
not on external convolution legs (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstBulkFiniteWindow_summand_eventually
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (i : FirstTreeInputTupleIndex P) :
    ∀ᶠ window : Finset HexVertex in atTop, ∀ S : Finset FieldOccurrence,
      firstBulkRestrictedSummand (firstBulkInputFootprint input L T)
        (firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites) window i S =
      firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S := by
  filter_upwards [eventually_finset_atTop_subset (firstBulkInputFootprint input L T i)]
    with window hwindow S
  exact if_pos hwindow

/-- The fixed-root limit for the actual finite-window kernel at fixed
source data. The root is quantified before taking the window limit,
as explicitly required in the proof of Theorem 5.13 [`thm:bulk-first-step`]. -/
def FirstBulkWindowConvergenceAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ)
    (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) →
    ∀ (sites : ℕ ≃ (ℤ × ℤ)) (root : FieldOccurrence),
    let input := firstSourceFiniteInputMap J
    let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ input
    Tendsto (fun window : Finset HexVertex => ∑' S : Finset FieldOccurrence,
      if root ∈ S then
        ‖firstBulkFiniteWindowEffectiveKernel input coefficient L T D ζ radius sites window S -
          firstSourceEffectiveKernel input coefficient L T D ζ radius sites S‖ *
          c.val^S.card*Real.exp (a.val*anchoredTreeLength S) else 0)
      atTop (nhds 0)

/-- Absolute source bounds discharge dominated convergence for every
actual input-window restriction, without another hypothesis on kernels. -/
theorem firstBulkWindowConvergenceAt_of_firstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (twist : Fin 3 → ℂ)
    (h : FirstSourcesAt Q L T D ζ radius c a R C twist) :
    FirstBulkWindowConvergenceAt Q L T D ζ radius c a R twist := by
  intro J A Afree hA hfree sites root
  exact firstBulkFiniteWindowEffectiveKernel_anchored_tendsto_of_firstSourcesAt
    Q L T D ζ radius R c a C hC twist h J A Afree hA hfree sites root

set_option backward.isDefEq.respectTransparency false in
/-- The genuine finite-window fast Gaussian identity and its scalar
normalization, Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. Both sides use the original
canonical insertion; the exponential is defined independently of its
connected logarithm. -/
def FirstBulkFastIdentityAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) →
    ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
    ∀ window : Finset HexVertex,
    let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J
    firstSourceInteractionWindowGaussianExponential L T D ζ radius c site J coefficient window =
      NormedSpace.exp (firstBulkWindowConstant L T D ζ radius c site J coefficient window • 1 +
        firstBulkWindowPotential L T D ζ radius c site J coefficient window) ∧
    (monomialBasis dout).coord ∅
      (firstBulkWindowPotential L T D ζ radius c site J coefficient window) = 0 ∧
    firstBulkWindowConstant L T D ζ radius c site J coefficient window =
      ∑' i, firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i ∅

/-- The proved source convergence supplies all absolute convergence
needed for the analytic Gaussian identity and its prescribed branch. -/
theorem firstBulkFastIdentityAt_of_firstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ)
    (C : ℝ≥0∞) (twist : Fin 3 → ℂ)
    (h : FirstSourcesAt Q L T D ζ radius c a R C twist) :
    FirstBulkFastIdentityAt Q L T D ζ radius c.val R twist := by
  intro J A Afree hA hfree dout site hinj window
  exact firstBulkWindowGaussian_identity_of_summable L T D ζ radius c.val site J _ window
    ((h.1.1 J A Afree hA hfree).2 dout site hinj
      (firstSourceInteractionBoundingWindow L T J window)).2.1

/-- One source-polydisc parameter choice gives the actual fixed-root
window limits and the fast Gaussian identity for every physical window.
Only the honeycomb-parity and free-liquid inputs are assumed. This is an assembly helper;
zero-source translation covariance and the remaining-field generating
function identification are not included in its conclusion. -/
theorem firstBulkWindowConvergence_gaussian_of_externalInputs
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
        FirstBulkFastIdentityAt Q L T D ζ.toFun d c.val ρ twist := by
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
    firstBulkFastIdentityAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hs⟩

end TiltedIsing.Impl.RG
