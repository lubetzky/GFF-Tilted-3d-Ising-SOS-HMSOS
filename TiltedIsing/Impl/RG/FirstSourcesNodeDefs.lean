-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesInteractionAnalytic
public import TiltedIsing.Impl.RG.FirstSourcesWindowNormal
public import TiltedIsing.Impl.RG.FirstSourcesGlobalConvergence
public import TiltedIsing.Impl.RG.FirstSourcesSpatialCriterion
public import TiltedIsing.Impl.RG.FirstSourcesSpatialFree
import Mathlib.Tactic

/-! # The source analyticity conclusion in the actual first-integration objects

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. All statements refer to the original canonical mixed
Berezin cumulants, their actual global effective kernel, and the
independently defined Gaussian integral of the exponential insertion.
Pure edge sources are inside the same cumulants. The extensive constant
is included by allowing the empty external monomial in every window.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The complete source conclusion at fixed coefficient data, Step 6 of the proof of Proposition 5.12 [`st:first-sources`]: uniform absolute convergence, anchored global kernels,
the actual Gaussian exponential identity, joint source analyticity,
and termwise Fréchet differentiation on every smaller source ball. -/
def FirstSourcesSupportedAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ) (C : ℝ≥0∞)
    (twist : Fin 3 → ℂ) : Prop :=
  (∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) →
    let input := firstSourceFiniteInputMap J
    let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ input
    (∀ sites : ℕ ≃ (ℤ × ℤ),
      (∀ x : FieldOccurrence,
        (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
          ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
            (‖firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S‖ *
              c.val^S.card * Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ C) ∧
      anchoredKernelNorm (firstSourceEffectiveKernel input coefficient L T D ζ radius sites) a c ≤ C ∧
      ∀ S : Finset FieldOccurrence, S.Nonempty →
        Summable (fun i => ‖firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S‖) ∧
        Summable (fun i => firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites i S)) ∧
    ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site → ∀ window : Finset HexVertex,
      let X := firstSourceCombinedWindowCoefficient L T D ζ radius c.val site input coefficient window
      let f := firstSourceSupportedWindowGaussianMomentSeries L T D ζ radius c.val site J coefficient window
      (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
        ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal ‖X i U‖) ≤ (window.card : ℝ≥0∞)*C ∧
      (∀ U, Summable (fun i => ‖X i U‖)) ∧
      Summable (fun m => ‖firstSourceOrdinaryLogCoefficient f m‖) ∧
      NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient f m) =
        firstSourceSupportedWindowGaussianExponential L T D ζ radius c.val site J coefficient window ∧
      ∀ U, (monomialBasis dout).coord U (∑' m, firstSourceOrdinaryLogCoefficient f m) = ∑' i, X i U) ∧
  ∀ (J : Finset FirstSourceEdge) (dout : ℕ) (site : Fin dout → ℤ × ℤ),
    Function.Injective site → ∀ (window : Finset HexVertex) (U : Finset (Fin (2*dout))),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E],
    ∀ (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ) (Afree : FirstSourceEdge → E →L[ℂ] ℂ),
    (∀ e, ‖A e‖ ≤ 1) → (∀ e, ‖Afree e‖ ≤ 1) →
    let Y := fun (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J)) (y : E) =>
      firstSourceCombinedWindowCoefficient L T D ζ radius c.val site (firstSourceFiniteInputMap J)
        (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e y) J
          (fun e => Afree e y) ∘ firstSourceFiniteInputMap J) window i U
    AnalyticOnNhd ℂ (fun y => ∑' i, Y i y) (Metric.ball 0 R) ∧
      ∀ s : ℝ, 0 < s → s < R → ∀ y : E, ‖y‖ < s →
        HasSum (fun i => fderiv ℂ (Y i) y) (fderiv ℂ (fun z => ∑' i, Y i z) y)

set_option backward.isDefEq.respectTransparency false in
/-- Version of the actual finite interaction-window conclusion.
Every pure source is retained, with no containment in Ω assumed.
The auxiliary region is used only for this coarse absolute convergence
bound; sharper interaction-volume/source-cardinality bounds are separate. -/
def FirstSourcesInteractionAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ) (C : ℝ≥0∞)
    (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) →
    ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site → ∀ window : Finset HexVertex,
    let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J
    let X := firstSourceInteractionWindowCoefficient L T D ζ radius c.val site J coefficient window
    let f := firstSourceInteractionWindowGaussianMomentSeries L T D ζ radius c.val site J coefficient window
    (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
      ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal ‖X i U‖) ≤
        ((firstSourceInteractionBoundingWindow L T J window).card : ℝ≥0∞)*C ∧
    (∀ U, Summable (fun i => ‖X i U‖)) ∧
    Summable (fun m => ‖firstSourceOrdinaryLogCoefficient f m‖) ∧
    NormedSpace.exp (∑' m, firstSourceOrdinaryLogCoefficient f m) =
      firstSourceInteractionWindowGaussianExponential L T D ζ radius c.val site J coefficient window ∧
    ∀ U, (monomialBasis dout).coord U (∑' m, firstSourceOrdinaryLogCoefficient f m) = ∑' i, X i U

set_option backward.isDefEq.respectTransparency false in
/-- Joint analyticity and termwise source differentiation for the 
interaction window, including source-only coefficients. -/
def FirstSourcesInteractionJointAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ) (C : ℝ≥0∞)
    (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (dout : ℕ) (site : Fin dout → ℤ × ℤ),
    Function.Injective site → ∀ (window : Finset HexVertex) (U : Finset (Fin (2*dout))),
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E],
    ∀ (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ) (Afree : FirstSourceEdge → E →L[ℂ] ℂ),
    (∀ e, ‖A e‖ ≤ 1) → (∀ e, ‖Afree e‖ ≤ 1) →
    let Y := fun (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J)) (y : E) =>
      firstSourceInteractionWindowCoefficient L T D ζ radius c.val site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e y) J
          (fun e => Afree e y) ∘ firstSourceFiniteInputMap J) window i U
    AnalyticOnNhd ℂ (fun y => ∑' i, Y i y) (Metric.ball 0 R) ∧
      ∀ s : ℝ, 0 < s → s < R → ∀ y : E, ‖y‖ < s →
        HasSum (fun i => fderiv ℂ (Y i) y) (fderiv ℂ (fun z => ∑' i, Y i z) y)

/-- The first-source conclusion includes the actual interaction
restriction. The all-support restriction is retained as an internal
summability tool; it is not used as the physical source window. -/
def FirstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ) (C : ℝ≥0∞)
    (twist : Fin 3 → ℂ) : Prop :=
  FirstSourcesSupportedAt Q L T D ζ radius c a R C twist ∧
    FirstSourcesInteractionAt Q L T D ζ radius c a R C twist ∧
    FirstSourcesInteractionJointAt Q L T D ζ radius c a R C twist

set_option backward.isDefEq.respectTransparency false in
/-- The existing all-support estimates prove convergence and the Gaussian
identity for the corrected carrier by an exact finite-subfamily embedding.
No new hypothesis is imposed on the source node. -/
theorem firstSourcesAt_of_supported
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ) (C : ℝ≥0∞)
    (twist : Fin 3 → ℂ)
    (h : FirstSourcesSupportedAt Q L T D ζ radius c a R C twist) :
    FirstSourcesAt Q L T D ζ radius c a R C twist := by
  refine ⟨h,?_,?_⟩
  ·
    intro J A Afree hA hfree dout site hinj window
    dsimp only
    obtain ⟨hb,hs,_,_,_⟩ := (h.1 J A Afree hA hfree).2 dout site hinj
      (firstSourceInteractionBoundingWindow L T J window)
    obtain ⟨hl,he⟩ := firstSourceInteractionWindowGaussian_exp_log_of_summable
      L T D ζ radius c.val site J _ window hs
    refine ⟨?_,?_,hl,he,?_⟩
    · apply le_trans _ hb
      apply ENNReal.tsum_le_tsum
      intro i
      apply Finset.sum_le_sum
      intro U hU
      exact ENNReal.ofReal_le_ofReal
        (firstSourceInteractionWindowCoefficient_norm_le L T D ζ radius c.val site J _ window i U)
    · intro U
      exact firstSourceInteractionWindow_summable L T D ζ radius c.val site J _ window U (hs U)
    · intro U
      exact firstSourceInteractionWindowGaussian_log_coordinate_of_summable
        L T D ζ radius c.val site J _ window hs U
  · intro J dout site hinj window U E _ _ A Afree hA hfree
    dsimp only
    by_cases hR : 0 < R
    · have hRb : ‖(R : ℂ)‖ ≤ R := by
        simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
      have hs := ((h.1 J (fun _ => (R : ℂ)) (fun _ => (R : ℂ))
        (fun _ => hRb) (fun _ _ => hRb)).2 dout site hinj
          (firstSourceInteractionBoundingWindow L T J window)).2.1 U
      have hsum := firstSourceInteractionWindow_summable L T D ζ radius c.val site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J (fun _ => (R : ℂ)) ∘
          firstSourceFiniteInputMap J) window U hs
      refine ⟨firstSourceInteractionWindow_jointAnalytic_of_majorant Q L T D ζ radius c.val R hR
        site twist J window U E A Afree hA hfree hsum,?_⟩
      intro s hspos hsR y hy
      exact firstSourceInteractionWindow_termwise_fderiv_of_majorant Q L T D ζ radius c.val R hR
        site twist J window U E A Afree hA hfree hsum s hspos hsR y hy
    · constructor
      · intro y hy
        have hh : ‖y‖ < R := by simpa using hy
        exact False.elim (not_lt_of_ge ((le_of_not_gt hR).trans (norm_nonneg y)) hh)
      · intro s hspos hsR
        exact False.elim (not_lt_of_ge ((le_of_not_gt hR).trans hspos.le) hsR)

end TiltedIsing.Impl.RG
