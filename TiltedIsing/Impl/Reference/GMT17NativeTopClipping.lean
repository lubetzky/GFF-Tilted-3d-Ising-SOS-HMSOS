-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopSpatialTail
public import TiltedIsing.Impl.Reference.GMT17NativeTopPair
public import TiltedIsing.Impl.Reference.GMT17NativeTopOutputMass

import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import all TiltedIsing.Impl.Reference.GMT17NativeTopUnionMass
import Mathlib.Tactic

/-! # Clipping the actual top connected coefficient by vertex diameter

The restriction acts on the full tuple of insertions. It removes a
tuple with a distant contracted vertex even if the retained fields
all lie close to the anchor.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster
open scoped ENNReal InnerProductSpace

private noncomputable def topTupleTerm (n : ℕ) (v : ℝ) (k : ℕ)
    (τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n)))) : Algebra (2 * pairCount n) :=
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let W := nativeChargedInput n (barePotential n v)
  let b := monomialBasis (2 * pairCount n)
  (∏ i, b.repr W (τ i)) • gaussianCovarianceJointCumulant C (fun i => diagSub _ (b (τ i)))

/-- The charged top-shell connected coefficient restricted to input
tuples whose union has diameter less than `D`. -/
noncomputable def topClippedLogCoefficient (n : ℕ) (v : ℝ) (k : ℕ) (D : ℝ) :
    Algebra (2 * pairCount n) :=
  ((k + 1).factorial : ℂ)⁻¹ •
    ∑ τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n))),
      if nativeSupportMoment n (Finset.univ.biUnion τ) < ENNReal.ofReal (1 + D)
      then topTupleTerm n v k τ else 0

private noncomputable def topOmitted (n : ℕ) (v : ℝ) (k : ℕ) (D : ℝ) :
    Algebra (2 * pairCount n) :=
  ((k + 1).factorial : ℂ)⁻¹ •
    ∑ τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n))),
      if ENNReal.ofReal (1 + D) ≤ nativeSupportMoment n (Finset.univ.biUnion τ)
      then topTupleTerm n v k τ else 0

private theorem siteLogCoefficient_top_eq_clip_add_omitted (n : ℕ) (v : ℝ) (k : ℕ) (D : ℝ) :
    siteLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
      (nativeChargedInput n (barePotential n v)) (k + 1) =
      topClippedLogCoefficient n v k D + topOmitted n v k D := by
  rw [siteLogCoefficient, cumulant_diagSub_eq_sum]
  unfold topClippedLogCoefficient topOmitted
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  change topTupleTerm n v k τ = _
  by_cases h : nativeSupportMoment n (Finset.univ.biUnion τ) < ENNReal.ofReal (1 + D)
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private theorem topTupleTerm_support (n : ℕ) (v : ℝ) (k : ℕ)
    (τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n))))
    (S : Finset (Fin (2 * (2 * pairCount n))))
    (hS : (monomialBasis (2 * pairCount n)).coord S (topTupleTerm n v k τ) ≠ 0) :
    S ⊆ Finset.univ.biUnion τ := by
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let W := nativeChargedInput n (barePotential n v)
  let b := monomialBasis (2 * pairCount n)
  have h :
      (∏ i, b.repr W (τ i)) • b.coord S
        (gaussianCovarianceJointCumulant C (fun i => diagSub _ (b (τ i)))) ≠ 0 := by
    simpa only [topTupleTerm, map_smul, C, W, b] using hS
  rw [smul_eq_mul, mul_ne_zero_iff] at h
  have heven (i : Fin (k + 1)) : Even (τ i).card := by
    by_contra hi
    exact h.1 (Finset.prod_eq_zero (Finset.mem_univ i) (chargedBare_coord_zero n v (τ i) (Or.inr hi)))
  obtain ⟨γ, _, hγ⟩ := nativeChargedCovariance_gram 0 (ρ := 0) zero_lt_one
  obtain ⟨u, w, hgram, hu, hw⟩ := hγ n 0 (by simp)
  exact coord_cumulant_subset_of_ne_zero C u w hgram hu hw τ heven h.2

private theorem topOmitted_mass_le (n : ℕ) (v : ℝ) (k : ℕ) (D : ℝ)
    (g : Fin (2 * (2 * pairCount n))) :
    ENNReal.ofReal (rootedSpatialMass (nativeGeneratorPosition n) g 1 (topOmitted n v k D)) ≤
      topTupleMass n v k g (fun Z =>
        if ENNReal.ofReal (1 + D) ≤ nativeSupportMoment n Z then nativeSupportMoment n Z else 0) := by
  classical
  let P (τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n)))) :=
    ENNReal.ofReal (1 + D) ≤ nativeSupportMoment n (Finset.univ.biUnion τ)
  let Y τ := if P τ then topTupleTerm n v k τ else 0
  let M := rootedSpatialMass (nativeGeneratorPosition n) g 1
  have hf : (0 : ℝ) < (k + 1).factorial := by positivity
  have hterm (τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n)))) :
      ENNReal.ofReal (M (Y τ)) ≤
        ∑ S : Finset (Fin (2 * (2 * pairCount n))),
          ENNReal.ofReal (if g ∈ S then
            ‖(monomialBasis (2 * pairCount n)).coord S (topTupleTerm n v k τ)‖ else 0) *
            (if P τ then nativeSupportMoment n (Finset.univ.biUnion τ) else 0) := by
    change ENNReal.ofReal (rootedSpatialMass _ g 1 (Y τ)) ≤ _
    rw [ofReal_nativeRootedSpatialMass n g zero_le_one]
    simp only [one_pow, mul_one]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hP : P τ
    · simp only [Y, hP, ite_true]
      by_cases hS : (monomialBasis (2 * pairCount n)).coord S (topTupleTerm n v k τ) = 0
      · simp [hS]
      · exact mul_le_mul' le_rfl (nativeSupportMoment_mono n (topTupleTerm_support n v k τ S hS))
    · simp [Y, hP]
  have hsum : ENNReal.ofReal (M (∑ τ, Y τ)) ≤ ∑ τ, ENNReal.ofReal (M (Y τ)) := by
    refine (ENNReal.ofReal_le_ofReal (rootedSpatialMass_sum_le _ g zero_le_one Finset.univ Y)).trans_eq ?_
    apply ENNReal.ofReal_sum_of_nonneg
    intro τ _
    unfold rootedSpatialMass
    exact Finset.sum_nonneg fun S _ => by
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (supportDiameterWeight_nonneg _ _))
      · exact le_rfl
  change ENNReal.ofReal (M (((k + 1).factorial : ℂ)⁻¹ • ∑ τ, Y τ)) ≤ _
  simp only [M, rootedSpatialMass_smul, norm_inv, Complex.norm_natCast]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hf.le), ENNReal.ofReal_inv_of_pos hf, ENNReal.ofReal_natCast]
  refine mul_le_mul' le_rfl (hsum.trans ?_)
  refine Finset.sum_le_sum fun τ _ => (hterm τ).trans_eq ?_
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : g ∈ S
  · simp [topTupleTerm, hS, norm_mul, P]
  · simp [hS]

/-- Uniform finite-window approximation of the charged top-shell
coefficient in the anchored first-moment norm. -/
theorem topClippedLogCoefficient_error :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k g (D : ℝ), 0 ≤ D →
      ENNReal.ofReal (rootedSpatialMass (nativeGeneratorPosition n) g 1
        (siteLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
          (nativeChargedInput n (barePotential n v)) (k + 1) -
            topClippedLogCoefficient n v k D)) ≤
        ENNReal.ofReal (B * |v| * (1 / 2 : ℝ) ^ k) * (ENNReal.ofReal (1 + D))⁻¹ := by
  obtain ⟨B, r, hB, hr, htail⟩ := topTupleMass_spatialTail_bound
  refine ⟨B, r, hB, hr, fun n v hv k g D hD => ?_⟩
  rw [siteLogCoefficient_top_eq_clip_add_omitted n v k D, add_sub_cancel_left]
  exact (topOmitted_mass_le n v k D g).trans (htail n v hv k g D hD)

end TiltedIsing.Impl.Reference.GMT17Native
