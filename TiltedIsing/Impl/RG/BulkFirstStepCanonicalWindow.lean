-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepInteractionRootBudget
public import TiltedIsing.Impl.RG.FirstSourcesSpatialWindow
import Mathlib.Tactic

/-! # Actual cumulants: a source-cardinality constant bound

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The bound applies to all physical finite windows and
all original connected cumulants, including the empty output monomial.
It retains separate interaction-volume and free-source-cardinality costs.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers TiltedIsing.Impl

set_option backward.isDefEq.respectTransparency false in
/-- Local root estimates yield the refined constant bound for the
actual Gaussian connected series, and prove its absolute convergence. -/
theorem firstBulkCanonicalWindow_split_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d b a c Cg u v δ ρ G : ℝ)
    (hc : 0 ≤ c) (hv : 0 < v) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ ρ)
    (hrow : ∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G)
    (hinter : ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ d b a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal δ)
    {dout : ℕ} (site : Fin dout → ℤ × ℤ) (hinj : Function.Injective site)
    (window : Finset HexVertex)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*d) 0 z‖))
    (hdet : ∀ p, firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (hq : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ+
      (Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u))*ρ)/ENNReal.ofReal v) < 1) :
    let H := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u)
    let C := ((window.card : ℝ≥0∞)*ENNReal.ofReal δ +
      (J.card : ℝ≥0∞)*2*ENNReal.ofReal (H*ρ)) /
        (1-4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v))
    (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
      ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal
        ‖firstSourceInteractionWindowCoefficient L T D ζ d c site J
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
          window i U‖) ≤ C ∧
    ∀ U : Finset (Fin (2*dout)), Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceInteractionWindowCoefficient L T D ζ d c site J
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
        window i U‖) := by
  let H := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u)
  let C := ((window.card : ℝ≥0∞)*ENNReal.ofReal δ +
      (J.card : ℝ≥0∞)*2*ENNReal.ofReal (H*ρ)) /
        (1-4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v))
  have hC : C ≠ ∞ := ENNReal.div_ne_top (by finiteness)
    (ne_of_gt (tsub_pos_iff_lt.mpr hq))
  have hcc : c ≤ 2*Real.exp 1*c := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have hbound := firstSourceInteractionWindow_bound_of_rootSum L T D ζ d (2*a) b c
    (2*Real.exp 1*c) (by positivity) hb hc hcc site hinj
    J
    (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
    Cg u W B hgram
    (fun p => firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree
      hdet (firstSourceFiniteInputMap J p)) hs
    (fun p => by
      cases p with
      | inl p =>
        change (firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2).Nonempty
        rw [firstTreeCanonicalInputData_support]
        exact firstTreeCanonicalInputSupport_nonempty p
      | inr e =>
        change (firstTreePatchSupport (firstSourceFreePatch e.val)).Nonempty
        rw [firstSourceFreePatch_support]
        exact Finset.Nonempty.image ⟨blackVertex e.val.1,by simp [firstSourceFreeSupport]⟩ _)
    window C hC (by
      apply (Finset.sum_le_sum (s := firstSourceInteractionBoundingWindow L T J window) (fun x _ =>
        firstSourcePatternSeries_mono_activity _ _ _ _ (fun p => ?_) x)).trans
        (firstBulkCanonicalInteractionRootSum_split_bound Q L T D ζ d b a c Cg u v δ ρ G hc hv hδ hρ hρ₁
          W B hgram twist htwist J A Afree hfree hrow hinter window)
      by_cases hp : p ∈ firstSourceInteractionWindowInputSet L T J window
      · simp only [if_pos hp]
        unfold firstSourceCombinedSpatialActivity
        apply ENNReal.ofReal_le_ofReal
        apply le_mul_of_one_le_right
        · exact firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ (by positivity) _ _ _
        · exact Real.one_le_exp (by positivity)
      · simp only [if_neg hp,le_refl])
  exact ⟨hbound.1,fun U => (hbound.2 U).1⟩

end TiltedIsing.Impl.RG
