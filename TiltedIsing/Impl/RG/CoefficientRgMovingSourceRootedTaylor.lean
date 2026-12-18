-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceCombinedSpatial
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylorWeight
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceMarkedLocation
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceOutputExhaustion
import Mathlib.Tactic

/-! # The moving source Taylor bound before summing the input tuples -/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann Lozenge
open scoped BigOperators ENNReal

variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
variable {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}

/-- Each original moving tuple is bounded at the common source radius
by its padded pattern-tree weight times the sum of its physical input-
and output-root profiles. The log factorial remains attached to the
tuple (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstStepTaylorTuple_spatial_bound
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : ι) (a c ρ : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (root : FieldOccurrence)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation K.covariance K.weights y Cg u₀ W B)
    (hdet : ∀ p, movingSourceVertexMajorant Q K.weights (fun _ => (ρ : ℂ)) p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    let support := fun p : FirstSourceCombinedInput =>
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv
    let activity := firstStepFamilySourceCombinedSpatialActivity id L T K y a c
      (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (ρ : ℂ)) p : ℂ)) W B
    (∑' m : FirstBulkSourceMultiIndex, ∑ U : Finset (Fin (2*n)),
      let S := U.image (firstTreeWindowOutput sites n)
      if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
        (‖(monomialBasis n).coord U (movingSourceTupleTaylor Q K.weights m i •
          movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)‖ *
          c ^ U.card * ρ ^ firstBulkSourceDegree m *
          Real.exp (a * anchoredTreeLength (firstBulkSourceMarkedSupport S m)))
      else 0) ≤
      firstTreePatternTupleWeight support activity (firstStepFamilyEndpointEdges K (2*a)) i.2 *
        ((if root ∈ firstBulkTupleLocations i.2 then 1 else 0) +
          2 * ∑ v, ∑ x ∈ support (i.2 v),
            firstStepFamilyCommonRootLeg K.weights (K.externalKernel y) C.externalExponent (2*a) root x) /
        ((i.1+1).factorial : ℝ≥0∞) := by
  intro support activity
  let coefficient := fun p : FirstSourceCombinedInput =>
    (movingSourceVertexMajorant Q K.weights (fun _ => (ρ : ℂ)) p : ℂ)
  let mass : ℝ := ∏ v, movingSourceVertexMajorant Q K.weights (fun _ => (ρ : ℂ)) (i.2 v)
  let t (m : FirstBulkSourceMultiIndex) := movingSourceTupleTaylor Q K.weights m i
  let w (m : FirstBulkSourceMultiIndex) := ‖t m‖ * ρ ^ firstBulkSourceDegree m
  let pol := movingFirstSourceCombinedCumulant L T K y c (firstTreeWindowSite sites n) i.2
    (coefficient ∘ i.2)
  let marks (m : FirstBulkSourceMultiIndex) := m.support.biUnion firstBulkSourceEdgeOccurrences
  let output := firstTreeWindowOutput sites n
  let bound := firstTreePatternTupleWeight support activity (firstStepFamilyEndpointEdges K (2*a)) i.2 *
    ((if root ∈ firstBulkTupleLocations i.2 then 1 else 0) +
      2 * ∑ v, ∑ x ∈ support (i.2 v),
        firstStepFamilyCommonRootLeg K.weights (K.externalKernel y) C.externalExponent (2*a) root x)
  let f : ℝ≥0∞ := ((i.1+1).factorial : ℝ≥0∞)
  have hw (m : FirstBulkSourceMultiIndex) : 0 ≤ w m :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)
  have hmass : 0 ≤ mass := Finset.prod_nonneg fun _ _ => movingSourceVertexMajorant_nonneg Q K.weights _ _
  have hprod : (∏ v, coefficient (i.2 v)) = (mass : ℂ) := by
    simp only [coefficient, mass, Complex.ofReal_prod]
  obtain ⟨hs, hsum⟩ := movingSourceTupleTaylor_weighted_le Q K.weights ρ hρ i
  change Summable w at hs
  change (∑' m, w m) ≤ mass at hsum
  have hpart (m : FirstBulkSourceMultiIndex) (hm : t m ≠ 0) :
      firstBulkMarkedPolynomialNorm pol output (marks m) a root ≤ bound := by
    have hsite : Function.Injective (firstTreeWindowSite sites n) :=
      fun _ _ h => Fin.ext (sites.injective h)
    have hd (v : Fin (i.1+1)) (hv : coefficient (i.2 v) ≠ 0) :
        (selectedPatchMatrix (firstSourceCombinedData L T (i.2 v)).2.2 K.weights).det ≠ 0 :=
      hdet (i.2 v) (fun h => hv (by simp [coefficient, h]))
    let colour := fun j => (firstTreeWindowOutput sites n j).1
    have hout : (fun j => (colour j, firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) =
        firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    have hb := firstStepFamilyCombinedCumulant_source_root_bound id L T K y a c
      ha C.externalExponent_pos.le han ha₁ hc (K.external_summable y)
      (firstTreeWindowSite sites n) hsite colour root
      (hout.symm ▸ firstTreeWindowOutput_injective sites n) Cg u₀ W B hgram i.2 coefficient (marks m)
      (movingSourceTupleTaylor_marks Q K.weights i m hm) hd
    rw [hout] at hb
    exact hb
  by_cases hz : mass = 0
  · have hzero (m : FirstBulkSourceMultiIndex) : w m = 0 :=
      le_antisymm ((hs.le_tsum m (fun j _ => hw j)).trans (hsum.trans_eq hz)) (hw m)
    apply le_trans _ (bot_le : 0 ≤ bound / f)
    apply le_of_eq
    apply ENNReal.tsum_eq_zero.mpr
    intro m
    apply Finset.sum_eq_zero
    intro U _
    dsimp only
    split_ifs
    · rw [map_smul, smul_eq_mul, norm_mul]
      have he : ‖t m‖ * ρ ^ firstBulkSourceDegree m = 0 := hzero m
      change ENNReal.ofReal (‖t m‖ * _ * c ^ U.card *
        ρ ^ firstBulkSourceDegree m * _) = 0
      rw [show ∀ x z : ℝ, ‖t m‖ * x * c ^ U.card * ρ ^ firstBulkSourceDegree m * z =
          (‖t m‖ * ρ ^ firstBulkSourceDegree m) * (x * c ^ U.card * z) from fun x z => by ring,
        he, zero_mul, ENNReal.ofReal_zero]
    · rfl
  have hmpos := lt_of_le_of_ne hmass (Ne.symm hz)
  have hrow (m : FirstBulkSourceMultiIndex) :
      (∑ U : Finset (Fin (2*n)), let S := U.image output
        if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
          (‖(monomialBasis n).coord U (t m • movingFirstSourceUnitTerm L T K y
            (firstTreeWindowSite sites n) i)‖ * c ^ U.card * ρ ^ firstBulkSourceDegree m *
            Real.exp (a * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) ≤
        ENNReal.ofReal (w m / mass) * (bound / f) := by
    by_cases ht : t m = 0
    · simp [ht]
    have hfactor (U : Finset (Fin (2*n))) :
        ‖(monomialBasis n).coord U (t m • movingFirstSourceUnitTerm L T K y
          (firstTreeWindowSite sites n) i)‖ * c ^ U.card * ρ ^ firstBulkSourceDegree m =
          (w m / mass / ((i.1+1).factorial : ℝ)) * ‖(monomialBasis n).coord U pol‖ := by
      have hpol : pol = (mass : ℂ) •
          movingFirstSourceCombinedCumulant L T K y c (firstTreeWindowSite sites n) i.2 1 := by
        unfold pol
        rw [movingFirstSourceCombinedCumulant_coefficient]
        change (∏ v, coefficient (i.2 v)) • _ = _
        rw [hprod]
      rw [hpol, movingFirstSourceUnitTerm]
      simp only [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hmass, w]
      have hscale := congrArg norm (movingFirstSourceCombinedCumulant_scale_coordinate L T K y c
        (firstTreeWindowSite sites n) i.2 1 U)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at hscale
      rw [hscale]
      field_simp
      <;> ring
    simp_rw [hfactor, firstBulkSourceMarkedSupport, Finset.union_comm]
    let k := w m / mass / ((i.1+1).factorial : ℝ)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have he (U : Finset (Fin (2*n))) :
        (if root ∈ marks m ∪ U.image output then ENNReal.ofReal
          (k * ‖(monomialBasis n).coord U pol‖ *
            Real.exp (a * anchoredTreeLength (marks m ∪ U.image output))) else 0) =
        ENNReal.ofReal k * (if root ∈ marks m ∪ U.image output then ENNReal.ofReal
          (‖(monomialBasis n).coord U pol‖ *
            Real.exp (a * anchoredTreeLength (marks m ∪ U.image output))) else 0) := by
      split_ifs <;> simp [mul_assoc, ENNReal.ofReal_mul hk]
    change (∑ U, (if root ∈ marks m ∪ U.image output then ENNReal.ofReal
          (k * ‖(monomialBasis n).coord U pol‖ *
            Real.exp (a * anchoredTreeLength (marks m ∪ U.image output))) else 0)) ≤ _
    simp only [he]
    rw [← Finset.mul_sum]
    change ENNReal.ofReal k * firstBulkMarkedPolynomialNorm pol output (marks m) a root ≤ _
    refine (mul_le_mul_of_nonneg_left (hpart m ht) bot_le).trans_eq ?_
    rw [show ENNReal.ofReal k = ENNReal.ofReal (w m / mass) / f by
      dsimp [k, f]
      rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < ((i.1+1).factorial : ℝ)),
        ENNReal.ofReal_natCast]]
    simp only [div_eq_mul_inv]
    ac_rfl
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun m => div_nonneg (hw m) hmass) (hs.div_const _)]
  have hle : ENNReal.ofReal (∑' m, w m / mass) ≤ 1 := by
    rw [tsum_div_const, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hmpos).mpr hsum)
  exact (mul_le_mul_of_nonneg_right hle bot_le).trans_eq (one_mul _)

end TiltedIsing.Impl.RG
