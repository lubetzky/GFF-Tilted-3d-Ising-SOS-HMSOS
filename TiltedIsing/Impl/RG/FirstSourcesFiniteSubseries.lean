-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCommonGaussian
public import TiltedIsing.Impl.RG.FirstSourcesCombinedConvergence
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Convergence of actual finite mixed-input Gaussian logarithms

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Finite input families are actual subfamilies of the
canonical mixed series, not a new cumulant model. Its proved absolute
tree sum dominates their regrouped logarithmic coefficients.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open scoped FirstSourceGaussianBanach
open Grassmann Lozenge Dimers

/-- Inclusion of all repeated tuples under an input embedding. -/
def firstSourceTupleEmbedding {I P : Type*} (e : I ↪ P) :
    FirstTreeInputTupleIndex I ↪ FirstTreeInputTupleIndex P where
  toFun i := ⟨i.1,e ∘ i.2⟩
  inj' := by
    rintro ⟨r,p⟩ ⟨s,q⟩ h
    have hr : r = s := congrArg Sigma.fst h
    subst s
    have he := Sigma.mk.inj h
    have hpq : e ∘ p = e ∘ q := eq_of_heq he.2
    congr 1
    funext v
    exact e.injective (congrFun hpq v)

/-- For a finite input family, absolute tuple summability implies
absolute summability of the grouped activity orders. -/
theorem firstSource_finite_order_norm_summable {I : Type*} [Fintype I]
    (f : FirstTreeInputTupleIndex I → ℂ) (hf : Summable (fun i => ‖f i‖)) :
    Summable (fun r => ‖∑ p : Fin (r+1) → I, f ⟨r,p⟩‖) := by
  have hs := (summable_sigma_of_nonneg (fun i => norm_nonneg (f i))).mp hf
  apply hs.2.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  rw [tsum_fintype]
  exact norm_sum_le _ _

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary logarithm of the actual finite mixed insertion has
absolutely summable coefficients in each original external monomial,
whenever the canonical window series is absolutely summable. This
internal application lemma has a convergence premise; the canonical
source theorem supplies it from tree bounds. -/
theorem firstSourceCombined_log_summable_of_window
    {I P : Type} [Fintype I] [LinearOrder I]
    (e : I ↪ P) (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (window : Finset HexVertex)
    (hin : ∀ i, firstTreePatchSupport (firstSourceCombinedData L T (input (e i))).2.2 ⊆ window)
    (hs : ∀ U, Summable (fun i : FirstTreeInputTupleIndex P =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖)) :
    let S := fun i => (firstSourceCombinedData L T (input (e i))).2.2
    let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input (e i)))
      D ζ radius c site (coefficient ∘ e)
    ∀ U, Summable (fun m => ‖(monomialBasis d).coord U
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (externalCovarianceFunctional (firstTreePatchOriginalCovariance S D)) (∑ i, X i)) m)‖) := by
  dsimp only
  intro U
  let S := fun i => (firstSourceCombinedData L T (input (e i))).2.2
  let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input (e i)))
    D ζ radius c site (coefficient ∘ e)
  let f := firstSourceExternalMomentSeries
    (externalCovarianceFunctional (firstTreePatchOriginalCovariance S D)) (∑ i, X i)
  have hsub := (hs U).comp_injective (firstSourceTupleEmbedding e).injective
  have horders := firstSource_finite_order_norm_summable
    (fun i => firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window
      (firstSourceTupleEmbedding e i) U) hsub
  have he (r : ℕ) : (∑ p : Fin (r+1) → I,
      firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window
        (firstSourceTupleEmbedding e ⟨r,p⟩) U) =
      (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f (r+1)) := by
    have hh := congrArg ((monomialBasis d).coord U)
      (firstSourceCombinedTupleCumulant_log_coefficient L T D ζ radius c site
        (input ∘ e) (coefficient ∘ e) (r := r))
    simp only [map_sum,map_smul,smul_eq_mul,Function.comp_def] at hh
    change _ = (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient f (r+1)) at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [firstSourceCombinedWindowCoefficient,firstSourceTupleEmbedding,Function.Embedding.coeFn_mk,Function.comp_def]
    rw [if_pos (fun v => hin (p v))]
    simp only [firstSourceCombinedLogCoefficient,firstSourceTupleEmbedding,Function.comp_def,
      div_eq_mul_inv,mul_comm]
  simp_rw [he] at horders
  exact (summable_nat_add_iff 1).mp horders

set_option backward.isDefEq.respectTransparency false in
/-- Exact order-by-order equality of the original window cumulants and
the ordinary logarithm of the actual finite Gaussian insertion. -/
theorem firstSourceCombined_log_order_eq_window
    {I P : Type} [Fintype I] [LinearOrder I]
    (e : I ↪ P) (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (window : Finset HexVertex)
    (hin : ∀ i, firstTreePatchSupport (firstSourceCombinedData L T (input (e i))).2.2 ⊆ window)
    (U : Finset (Fin (2*d))) (r : ℕ) :
    let S := fun i => (firstSourceCombinedData L T (input (e i))).2.2
    let X := firstSourceCommonGaussianVertex S (fun i => firstSourceCombinedWord L T (input (e i)))
      D ζ radius c site (coefficient ∘ e)
    (∑ p : Fin (r+1) → I,
      firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window
        (firstSourceTupleEmbedding e ⟨r,p⟩) U) =
      (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (externalCovarianceFunctional (firstTreePatchOriginalCovariance S D)) (∑ i, X i)) (r+1)) := by
  dsimp only
  have hh := congrArg ((monomialBasis d).coord U)
    (firstSourceCombinedTupleCumulant_log_coefficient L T D ζ radius c site
      (input ∘ e) (coefficient ∘ e) (r := r))
  simp only [map_sum,map_smul,smul_eq_mul,Function.comp_def] at hh
  simp only [Function.comp_def]
  rw [← hh]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [firstSourceCombinedWindowCoefficient,firstSourceTupleEmbedding,Function.Embedding.coeFn_mk,Function.comp_def]
  rw [if_pos (fun v => hin (p v))]
  simp only [firstSourceCombinedLogCoefficient,firstSourceTupleEmbedding,Function.comp_def,
    div_eq_mul_inv,mul_comm]

end TiltedIsing.Impl.RG
