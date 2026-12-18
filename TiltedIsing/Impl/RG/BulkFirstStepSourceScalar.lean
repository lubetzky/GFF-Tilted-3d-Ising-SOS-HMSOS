-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceUniformity
public import TiltedIsing.Impl.RG.BulkFirstStepInteractionIdentity
import Mathlib.Tactic

/-! # Refined bound for the actual extensive scalar

Eq. (5.8) [`eq:bulk-small-kernel`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The scalar is independently defined
as the empty coefficient of the connected Gaussian logarithm. Its
bound follows from the actual mixed cumulant series before cancellation.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The cardinality estimate bounds the scalar of the actual Gaussian
logarithm, rather than merely a positive tree surrogate. -/
theorem firstBulkWindowConstant_sourceCardinality_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d : ℝ) (c a : {x : ℝ // 0 < x}) (ρ δ K : ℝ)
    (twist : Fin 3 → ℂ) (C : ℝ≥0∞)
    (hsource : FirstSourcesAt Q L T D ζ d c a ρ C twist)
    (hcard : FirstBulkSourceCardinalityAt Q L T D ζ d c.val ρ δ K twist)
    (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (hA : ∀ e, ‖A e‖ ≤ ρ) (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ ρ)
    {dout : ℕ} (site : Fin dout → ℤ × ℤ) (hinj : Function.Injective site)
    (window : Finset HexVertex) :
    ENNReal.ofReal ‖firstBulkWindowConstant L T D ζ d c.val site J
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window‖ ≤
      (window.card : ℝ≥0∞)*ENNReal.ofReal δ + (J.card : ℝ≥0∞)*ENNReal.ofReal (K*ρ) := by
  have hs := ((hsource.1.1 J A Afree hA hfree).2 dout site hinj
    (firstSourceInteractionBoundingWindow L T J window)).2.1
  rw [(firstBulkWindowGaussian_identity_of_summable L T D ζ d c.val site J _ window hs).2.2]
  calc
    _ ≤ ∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ENNReal.ofReal
        ‖firstSourceInteractionWindowCoefficient L T D ζ d c.val site J
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
          window i ∅‖ := by
      simpa only [ofReal_norm] using enorm_tsum_le_tsum_enorm
    _ ≤ ∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
        ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal
          ‖firstSourceInteractionWindowCoefficient L T D ζ d c.val site J
            (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
            window i U‖ := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact Finset.single_le_sum (f := fun U : Finset (Fin (2*dout)) => ENNReal.ofReal
        ‖firstSourceInteractionWindowCoefficient L T D ζ d c.val site J
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
          window i U‖) (fun _ _ => bot_le) (Finset.mem_univ ∅)
    _ ≤ _ := hcard J A Afree hA hfree dout site hinj window

end TiltedIsing.Impl.RG
