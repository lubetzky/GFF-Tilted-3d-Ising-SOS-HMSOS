-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceCumulants
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSummation
public import TiltedIsing.Impl.RG.FirstTreesCanonicalVolume
import Mathlib.Tactic

/-! # Convergence of the actual paired-source cumulant series

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The rooted criterion, the determinant change and all
word-order phases are discharged here. These are bounds on actual
ordinary-covariance, paired-source coefficients in every output window.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The source series rooted in a finite input window; every other
input is still summed over the entire plane. -/
noncomputable def firstTreeCanonicalSourceWindowTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (window : Finset HexVertex)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Algebra d :=
  if (rgPlanarPatternSupportFinset (i.2 0).1).image firstTreePatchVertexEquiv ⊆ window then
    firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i else 0

/-- Finiteness of the total polynomial coefficient norm proves genuine
absolute convergence even at the empty external set. -/
theorem firstTreePolynomialCoefficient_summable_of_totalNorm_ne_top
    {I : Type*} {d : ℕ} (X : I → Algebra d)
    (hs : (∑' i, ∑ U : Finset (Fin (2*d)),
      ENNReal.ofReal ‖(monomialBasis d).coord U (X i)‖) ≠ ∞)
    (U : Finset (Fin (2*d))) :
    Summable (fun i => ‖(monomialBasis d).coord U (X i)‖) ∧
      Summable (fun i => (monomialBasis d).coord U (X i)) := by
  have hle : (∑' i, ENNReal.ofReal ‖(monomialBasis d).coord U (X i)‖) ≤
      ∑' i, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U (X i)‖ := by
    apply ENNReal.tsum_le_tsum
    intro i
    exact Finset.single_le_sum (f := fun V : Finset (Fin (2*d)) =>
      ENNReal.ofReal ‖(monomialBasis d).coord V (X i)‖)
      (fun _ _ => bot_le) (Finset.mem_univ U)
  have hn := ENNReal.summable_toReal (ne_top_of_le_ne_top hs hle)
  have hsum : Summable (fun i => ‖(monomialBasis d).coord U (X i)‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hn
  exact ⟨hsum,hsum.of_norm⟩

/-- Actual paired-source coefficients have a uniformly small marked
spatial sum and a single input-volume factor for the constant term.
There is no envelope, rooted criterion, nonsingularity or word-order
premise: these are all proved from the admissible input and parameters.
This theorem is conditional exactly on the honeycomb-parity and free-liquid inputs.
-/
theorem firstTreeSourceSeries_small_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d →
      FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : ℝ, 0 < a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
      (∀ (colour : Fin (2*dout) → Fin 4) (root : Fin (2*dout)),
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ.toFun d c site i)
            (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
          2*(ENNReal.ofReal ε*(18*ENNReal.ofReal (Real.exp (2*a))))) ∧
      (∀ window : Finset HexVertex,
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal
            ‖(monomialBasis dout).coord U
              (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c site window i)‖) ≤
            (window.card : ℝ≥0∞)*ENNReal.ofReal ε) ∧
      (∀ (window : Finset HexVertex) (U : Finset (Fin (2*dout))),
        Summable (fun i : FirstTreeInputTupleIndex FirstTreeCanonicalInput =>
          ‖(monomialBasis dout).coord U
            (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c site window i)‖) ∧
        Summable (fun i : FirstTreeInputTupleIndex FirstTreeCanonicalInput =>
          (monomialBasis dout).coord U
            (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c site window i))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hroot⟩ := firstTreeCanonicalRooted_small_of_externalInputs
    hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,ha,hab,ha₁,hs,hsmall⟩ := hroot D hw hD hprofile
  refine ⟨L,T,a,ha,?_⟩
  intro ε hε
  filter_upwards [hsmall ε hε] with β hβsmall
  intro hβ ξ hξ Q twist htwist dout site hinj
  obtain ⟨hdet,hrooted⟩ := hβsmall hβ ξ hξ Q twist htwist
  have hnorm := firstTreeCanonicalSourceSeriesTerm_coordinate_norm Q L T D twist ζ.toFun d c site hdet
  have hwindow (window : Finset HexVertex)
      (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*dout))) :
      ‖(monomialBasis dout).coord U
        (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c site window i)‖ =
      ‖(monomialBasis dout).coord U
        (firstTreeCanonicalWindowTerm Q L T D twist ζ.toFun d c site window i)‖ := by
    unfold firstTreeCanonicalSourceWindowTerm firstTreeCanonicalWindowTerm
    split_ifs
    · exact hnorm i U
    · rfl
  have hvolume (window : Finset HexVertex) :=
    firstTreeCanonicalWindow_absolute_bound_of_rooted_bound Q L T D twist ζ.toFun d b a c
      ha.le hb.le hc hs site hinj (3*(1+fatPatternGramConstant w)) u W B hgram
      window (ENNReal.ofReal ε) hrooted
  have hsourceVolume (window : Finset HexVertex) :
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal
          ‖(monomialBasis dout).coord U
            (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c site window i)‖) ≤
        (window.card : ℝ≥0∞)*ENNReal.ofReal ε := by
    simpa only [hwindow] using hvolume window
  refine ⟨?_,hsourceVolume,?_⟩
  · intro colour root
    have hmark := firstTreeCanonicalSeries_marked_bound_of_rooted_bound Q L T D twist ζ.toFun
      d b a c ha.le hb.le hab ha₁ hc hs site hinj colour root
      (3*(1+fatPatternGramConstant w)) u W B hgram (ENNReal.ofReal ε) hrooted
    simpa only [firstTreeMarkedPolynomialNorm,hnorm] using hmark
  · intro window U
    apply firstTreePolynomialCoefficient_summable_of_totalNorm_ne_top _ _ U
    exact ne_top_of_le_ne_top (by finiteness) (hsourceVolume window)

end TiltedIsing.Impl.RG
