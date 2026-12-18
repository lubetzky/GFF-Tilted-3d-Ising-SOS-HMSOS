-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesWindowGaussian
public import TiltedIsing.Impl.RG.FirstSourcesTupleRestriction
import Mathlib.Tactic

/-! # Identifying the actual summed window cumulants with the Gaussian logarithm

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The complete finite window carrier contains precisely
the inputs permitted by the original window restriction. Repeated tuple
regrouping therefore identifies the actual summed connected coefficients,
including the empty external monomial, with the Gaussian logarithm.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Gaussian logarithm agrees with the original canonical
window cumulant series in every external monomial. All sums used in the
identification are absolutely convergent by the supplied window bound. -/
theorem firstSourceSupportedWindowGaussian_log_coordinate_of_summable
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex)
    (hs : ∀ U, Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        (firstSourceFiniteInputMap J) coefficient window i U‖))
    (U : Finset (Fin (2*d))) :
    let f := firstSourceSupportedWindowGaussianMomentSeries L T D ζ radius c site J coefficient window
    (monomialBasis d).coord U (∑' m, firstSourceOrdinaryLogCoefficient f m) =
      ∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
        firstSourceCombinedWindowCoefficient L T D ζ radius c site
          (firstSourceFiniteInputMap J) coefficient window i U := by
  dsimp only
  let f := firstSourceSupportedWindowGaussianMomentSeries L T D ζ radius c site J coefficient window
  let e := firstSourceSupportedWindowInputEmbedding L T J window
  let term := fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
    firstSourceCombinedWindowCoefficient L T D ζ radius c site
      (firstSourceFiniteInputMap J) coefficient window i U
  have hlog := (firstSourceSupportedWindowGaussian_exp_log_of_summable L T D ζ radius c site
    J coefficient window hs).1
  let π : Algebra d →L[ℂ] ℂ := ((monomialBasis d).coord U).toContinuousLinearMap
  have hπ := hlog.of_norm.hasSum.map π π.continuous
  change HasSum (fun m => (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f m))
    ((monomialBasis d).coord U (∑' m, firstSourceOrdinaryLogCoefficient f m)) at hπ
  rw [← hπ.tsum_eq]
  have hshift := hπ.summable.sum_add_tsum_nat_add 1
  have hzero : firstSourceOrdinaryLogCoefficient f 0 = 0 := by
    simp [firstSourceOrdinaryLogCoefficient]
  simp only [Finset.sum_range_one,hzero,map_zero,zero_add] at hshift
  rw [← hshift]
  have horder (r : ℕ) :
      (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f (r+1)) =
        ∑ p : Fin (r+1) → FirstSourceSupportedWindowIndex L T J window,
          term (firstSourceTupleEmbedding e ⟨r,p⟩) := by
    exact (firstSourceCombined_log_order_eq_window e (firstSourceFiniteInputMap J) coefficient
      L T D ζ radius c site window (firstSourceSupportedWindowInputEmbedding_mem L T J window) U r).symm
  simp_rw [horder]
  have hsub := (hs U).of_norm.comp_injective (firstSourceTupleEmbedding e).injective
  have hgroup := hsub.tsum_sigma
  simp only [tsum_fintype] at hgroup
  change (∑' i : FirstTreeInputTupleIndex (FirstSourceSupportedWindowIndex L T J window),
    term (firstSourceTupleEmbedding e i)) =
      (∑' r, ∑ p : Fin (r+1) → FirstSourceSupportedWindowIndex L T J window,
        term (firstSourceTupleEmbedding e ⟨r,p⟩)) at hgroup
  rw [← hgroup]
  apply firstSourceTupleEmbedding_tsum e term
  intro i hi v
  have hin : ∀ v, firstTreePatchSupport
      (firstSourceCombinedData L T (firstSourceFiniteInputMap J (i.2 v))).2.2 ⊆ window := by
    by_contra hn
    exact hi (by simp only [term,firstSourceCombinedWindowCoefficient,if_neg hn])
  exact firstSourceSupportedWindowInputEmbedding_surjective L T J window (i.2 v) (hin v)

end TiltedIsing.Impl.RG
