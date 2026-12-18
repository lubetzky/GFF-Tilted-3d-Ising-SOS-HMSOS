-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
public import TiltedIsing.Impl.RG.FirstSourcesWindowInputs
public import TiltedIsing.Impl.RG.FirstSourcesCanonicalConvergence
import Mathlib.Tactic

/-! # The original Gaussian exponential on the complete window family

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Every input supported in the physical window is included
in the finite Gaussian insertion. Its normalized exponential moment is
defined independently of connected coefficients. The canonical tree
bound supplies the convergence needed for the analytic exp/log identity.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary moment series of the actual full window insertion under
normalized Gaussian Berezin integration. -/
noncomputable def firstSourceSupportedWindowGaussianMomentSeries
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : PowerSeries (Algebra d) :=
  let e := firstSourceSupportedWindowInputEmbedding L T J window
  let input := firstSourceFiniteInputMap J ∘ e
  let S := fun i => (firstSourceCombinedData L T (input i)).2.2
  let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input i))
    D ζ radius c site (coefficient ∘ e)
  firstSourceExternalMomentSeries (externalCovarianceFunctional
    (firstTreePatchOriginalCovariance S D)) (∑ i, X i)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized Gaussian integral of exp(V+J), on the entire physical
window family, with every external Grassmann coefficient retained. -/
noncomputable def firstSourceSupportedWindowGaussianExponential
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : Algebra d :=
  let e := firstSourceSupportedWindowInputEmbedding L T J window
  let input := firstSourceFiniteInputMap J ∘ e
  let S := fun i => (firstSourceCombinedData L T (input i)).2.2
  let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input i))
    D ζ radius c site (coefficient ∘ e)
  externalCovarianceFunctional (firstTreePatchOriginalCovariance S D) (NormedSpace.exp (∑ i, X i))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical absolute tuple bound implies the actual Gaussian
exponential identity for the full window, rather than just an arbitrary
finite subfamily. This is an internal application lemma. -/
theorem firstSourceSupportedWindowGaussian_exp_log_of_summable
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex)
    (hs : ∀ U, Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        (firstSourceFiniteInputMap J) coefficient window i U‖)) :
    let f := firstSourceSupportedWindowGaussianMomentSeries L T D ζ radius c site J coefficient window
    Summable (fun m => ‖firstSourceOrdinaryLogCoefficient f m‖) ∧
      NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient f m) =
        firstSourceSupportedWindowGaussianExponential L T D ζ radius c site J coefficient window := by
  dsimp only
  have hlog := firstSourceCombined_log_summable_of_window
    (firstSourceSupportedWindowInputEmbedding L T J window) (firstSourceFiniteInputMap J) coefficient
    L T D ζ radius c site window (firstSourceSupportedWindowInputEmbedding_mem L T J window) hs
  exact ⟨firstSourceExternal_norm_summable_of_coordinates _ hlog,
    firstSourceGaussian_exp_log_of_coordinates _ _ hlog⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual Gaussian analytic evaluation for the canonical admissible
family, with convergence proved from its tree bound. Exactly the honeycomb-parity and free-liquid inputs are assumed. Radius bounds make the cutoff nonvacuous.
This helper still precedes the complete source-node assembly. -/
theorem firstSourceCanonicalWindow_gaussian_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
        (Afree : FirstSourceEdge → ℂ),
      (∀ e, ‖A e‖ ≤ ρ₀) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ₀) →
      ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
      ∀ window : Finset HexVertex,
      let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J
      let f := firstSourceSupportedWindowGaussianMomentSeries L T D ζ.toFun d c site J coefficient window
      Summable (fun m => ‖firstSourceOrdinaryLogCoefficient f m‖) ∧
      NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient f m) =
        firstSourceSupportedWindowGaussianExponential L T D ζ.toFun d c site J coefficient window := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hconv⟩ :=
    firstSourceCanonicalWindow_converges_of_externalInputs hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,ρ,hρ,hρ₁,C,hC,hseries⟩ := hconv D hw hD hprofile
  refine ⟨L,T,ρ,hρ,hρ₁,?_⟩
  filter_upwards [hseries] with β hβseries
  intro hβ ξ hξ Q twist htwist J A Afree hA hfree dout site hinj window
  exact firstSourceSupportedWindowGaussian_exp_log_of_summable L T D ζ.toFun d c site J _ window
    (fun U => (hβseries hβ ξ hξ Q twist htwist J A Afree hA hfree dout site hinj window).2 U |>.1)

end TiltedIsing.Impl.RG
