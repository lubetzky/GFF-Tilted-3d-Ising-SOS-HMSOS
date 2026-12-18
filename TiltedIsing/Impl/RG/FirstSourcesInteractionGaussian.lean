-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
public import TiltedIsing.Impl.RG.FirstSourcesInteractionWindow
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
noncomputable def firstSourceInteractionWindowGaussianMomentSeries
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : PowerSeries (Algebra d) :=
  let e := firstSourceInteractionWindowInputEmbedding L T J window
  let input := firstSourceFiniteInputMap J ∘ e
  let S := fun i => (firstSourceCombinedData L T (input i)).2.2
  let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input i))
    D ζ radius c site (coefficient ∘ e)
  firstSourceExternalMomentSeries (externalCovarianceFunctional
    (firstTreePatchOriginalCovariance S D)) (∑ i, X i)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized Gaussian integral of exp(V+J), on the entire physical
window family, with every external Grassmann coefficient retained. -/
noncomputable def firstSourceInteractionWindowGaussianExponential
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : Algebra d :=
  let e := firstSourceInteractionWindowInputEmbedding L T J window
  let input := firstSourceFiniteInputMap J ∘ e
  let S := fun i => (firstSourceCombinedData L T (input i)).2.2
  let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input i))
    D ζ radius c site (coefficient ∘ e)
  externalCovarianceFunctional (firstTreePatchOriginalCovariance S D) (NormedSpace.exp (∑ i, X i))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical absolute tuple bound implies the actual Gaussian
exponential identity for the full window, rather than just an arbitrary
finite subfamily. This is an internal application lemma. -/
theorem firstSourceInteractionWindowGaussian_exp_log_of_summable
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex)
    (hs : ∀ U, Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        (firstSourceFiniteInputMap J) coefficient (firstSourceInteractionBoundingWindow L T J window) i U‖)) :
    let f := firstSourceInteractionWindowGaussianMomentSeries L T D ζ radius c site J coefficient window
    Summable (fun m => ‖firstSourceOrdinaryLogCoefficient f m‖) ∧
      NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient f m) =
        firstSourceInteractionWindowGaussianExponential L T D ζ radius c site J coefficient window := by
  dsimp only
  have hlog := firstSourceCombined_log_summable_of_window
    (firstSourceInteractionWindowInputEmbedding L T J window) (firstSourceFiniteInputMap J) coefficient
    L T D ζ radius c site (firstSourceInteractionBoundingWindow L T J window)
      (fun i => firstSourceInteractionWindow_support_subset L T J window _
        (firstSourceInteractionWindowInputEmbedding_mem L T J window i)) hs
  exact ⟨firstSourceExternal_norm_summable_of_coordinates _ hlog,
    firstSourceGaussian_exp_log_of_coordinates _ _ hlog⟩

/-- Absolute convergence of the corrected connected series follows by
subseries domination in the auxiliary finite bounding region. -/
theorem firstSourceInteractionWindow_summable
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) (U : Finset (Fin (2*d)))
    (hs : Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        (firstSourceFiniteInputMap J) coefficient
        (firstSourceInteractionBoundingWindow L T J window) i U‖)) :
    Summable (fun i => ‖firstSourceInteractionWindowCoefficient
      L T D ζ radius c site J coefficient window i U‖) := by
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => firstSourceInteractionWindowCoefficient_norm_le L T D ζ radius c site
      J coefficient window i U)

/-- The physical window moment series uses the carrier. -/
noncomputable abbrev firstSourceWindowGaussianMomentSeries :=
  firstSourceInteractionWindowGaussianMomentSeries

/-- The physical Gaussian exponential retains pure sources outside Ω. -/
noncomputable abbrev firstSourceWindowGaussianExponential :=
  firstSourceInteractionWindowGaussianExponential

end TiltedIsing.Impl.RG
