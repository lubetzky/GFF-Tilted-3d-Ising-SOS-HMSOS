-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopClipping
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse
import all TiltedIsing.Impl.Reference.GMT17NativeBareSpatial
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
import all TiltedIsing.Impl.Reference.GMT17NativeTopClipping
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Transport of the clipping predicate through the bare expansion

A support mask can be evaluated on the geometrical sites of the full
input words before summing the Majorana and auxiliary charge labels.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster GMT20Parameters
open scoped ENNReal

/-- Every nonzero coordinate of a charged bare word has exactly its
geometrical site support. In particular both charges preserve the mask. -/
theorem chargedBareWord_positionSupport_eq (n : ℕ) {k : ℕ} (x : Fin k → Position)
    (S : Finset (Fin (2 * (2 * pairCount n))))
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (ExteriorAlgebra.ιMulti ℂ k (fun i => chargedBareLeg n (x i))) ≠ 0) :
    S.image (nativeGeneratorPosition n) =
      Finset.univ.image (fun i => taylorTorusPoint (side n : ℝ) (realPosition (x i))) := by
  classical
  let e (i : Fin k) := chargedBareLeg n (x i)
  have hex : ∃ f : Fin k → Fin (2 * (2 * pairCount n)),
      S = Finset.univ.image f ∧ ∀ i, e i (f i) ≠ 0 := by
    by_contra! h
    have h' := firstTreeExternalWord_coord_bound e S
    have hzero (f : Fin k → Fin (2 * (2 * pairCount n))) :
        (∏ i, ‖e i (f i)‖) * (if S = Finset.univ.image f then 1 else 0) = 0 := by
      split_ifs with hf
      · obtain ⟨i, hi⟩ := h f hf
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero]), zero_mul]
      · exact mul_zero _
    simp only [hzero, Finset.sum_const_zero] at h'
    exact hS (norm_le_zero_iff.mp h')
  obtain ⟨f, rfl, hf⟩ := hex
  rw [Finset.image_image]
  congr 1
  funext i
  exact generatorPosition_of_chargedBareLeg n _ _ (hf i)

/-- A mask on the union of positions commutes with expansion of a
finite input family whose nonzero monomials have prescribed positions. -/
theorem maskedSupportLog_eq_maskedInputLog {d r : ℕ} {I P : Type*}
    [Fintype I] [DecidableEq P] (C : Matrix (Fin d) (Fin d) ℂ)
    (loc : Fin (2 * d) → P) (W : I → Algebra d) (S : I → Finset P)
    (hS : ∀ i T, (monomialBasis d).repr (W i) T ≠ 0 → T.image loc = S i)
    (weight : Finset P → ℂ) :
    (∑ τ : Fin (r + 1) → Finset (Fin (2 * d)),
      (weight ((Finset.univ.biUnion τ).image loc) *
        ∏ i, (monomialBasis d).repr (∑ j, W j) (τ i)) •
          siteMixedLogCoefficient C (fun i => monomialBasis d (τ i))) =
    ∑ σ : Fin (r + 1) → I,
      weight (Finset.univ.biUnion (fun i => S (σ i))) •
        siteMixedLogCoefficient C (fun i => W (σ i)) := by
  classical
  let A (τ : Fin (r + 1) → Finset (Fin (2 * d))) :=
    siteMixedLogCoefficient C (fun i => monomialBasis d (τ i))
  have hprod (τ : Fin (r + 1) → Finset (Fin (2 * d))) :
      (∏ i, (monomialBasis d).repr (∑ j, W j) (τ i)) =
        ∑ σ : Fin (r + 1) → I, ∏ i, (monomialBasis d).repr (W (σ i)) (τ i) := by
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Fintype.prod_sum]
  simp_rw [hprod, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [siteMixedLogCoefficient_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change (weight ((Finset.univ.biUnion τ).image loc) *
    ∏ i, (monomialBasis d).repr (W (σ i)) (τ i)) • A τ = _
  rw [smul_smul]
  by_cases hz : (∏ i, (monomialBasis d).repr (W (σ i)) (τ i)) = 0
  · simp [hz]
  · have hpos (i : Fin (r + 1)) : (τ i).image loc = S (σ i) :=
      hS _ _ (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i))
    rw [Finset.biUnion_image, show (fun i => (τ i).image loc) = fun i => S (σ i) from funext hpos]

/-- The actual top clipping can be performed on any decomposition of the
charged input that records the exact support of each summand. -/
theorem topClippedLogCoefficient_eq_maskedInputLog_of_support {I : Type*}
    [Fintype I] (n : ℕ) (v : ℝ) (s : ℕ) (d : ℝ)
    (W : I → Algebra (2 * pairCount n))
    (S : I → Finset (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))
    (hW : nativeChargedInput n (barePotential n v) = ∑ i, W i)
    (hS : ∀ i T, (monomialBasis (2 * pairCount n)).repr (W i) T ≠ 0 →
      T.image (nativeGeneratorPosition n) = S i) :
    topClippedLogCoefficient n v s d =
      ∑ σ : Fin (s + 1) → I,
        if ENNReal.ofReal (1 + Metric.diam (↑(Finset.univ.biUnion
          (fun i => S (σ i))) : Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))) <
          ENNReal.ofReal (1 + d)
        then siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
          (fun i => W (σ i)) else 0 := by
  classical
  let weight (T : Finset (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) : ℂ :=
    if ENNReal.ofReal (1 + Metric.diam (↑T : Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))) < ENNReal.ofReal (1 + d) then 1 else 0
  have H := maskedSupportLog_eq_maskedInputLog (r := s)
    (nativeChargedCovariance n (finiteCovariance n 0 0)) (nativeGeneratorPosition n) W S hS weight
  rw [← hW] at H
  refine Eq.trans ?_ (H.trans ?_)
  · rw [topClippedLogCoefficient, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [weight, nativeSupportMoment, topTupleTerm, siteMixedLogCoefficient,
      Finset.coe_image, Finset.coe_biUnion]
    split_ifs <;> simp [smul_smul, mul_comm]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [weight]
    split_ifs <;> simp

end TiltedIsing.Impl.Reference.GMT17Native
