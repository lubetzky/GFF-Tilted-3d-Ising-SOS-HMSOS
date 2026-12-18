-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardNormalization
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardEvaluation
public import TiltedIsing.Impl.RG.ReferenceLatticeCarrierTerminalMoments
import Mathlib.Tactic

/-! # Finite Ward moment evaluation on a general carrier -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The finite Grassmann exponential's truncation degree. -/
@[expose] noncomputable def referenceLatticeCarrierWardExpDegree (D : ReferenceLatticeCarrierDatum) : ℕ :=
  (Finset.univ : Finset (Finset (Fin (2 * Fintype.card (ReferenceLatticeCarrierFieldMode D))))).card + 1

/-- The unit interaction is nilpotent by the Grassmann dimension bound. -/
theorem referenceLatticeCarrierWardUnitInteraction_pow_eq_zero (D : ReferenceLatticeCarrierDatum)
    (v : (ℤ × ℤ) → ℂ) (n : ℕ) (hn : referenceLatticeCarrierWardExpDegree D ≤ n) :
    referenceLatticeCarrierInteraction D 1 v ^ n = 0 := by
  have h := referenceLatticeCarrierInteraction_even_zeroScalar D 1 v
  apply pow_eq_zero_of_le _ (grassmannEven_zeroScalar_pow _ h.1 h.2)
  refine le_trans ?_ hn
  simp only [referenceLatticeCarrierWardExpDegree, add_le_add_iff_right]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- The unnormalized Ward insertion is a finite polynomial in the bare coupling. -/
theorem referenceLatticeCarrierWardInsertion_eq_sum (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol Y =
      ∑ n ∈ Finset.range (referenceLatticeCarrierWardExpDegree D),
        (n.factorial : ℂ)⁻¹ * ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) ^ n *
          gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
            (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
            (referenceLatticeCarrierInteraction D 1 (fun p => P.adaptedPotentialFourier (pm p)) ^ n * Y) := by
  have hexp : grassmannExp (referenceLatticeCarrierGMT20WardInteraction P D pm)
      (referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar P D pm).1
      (referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar P D pm).2 =
      finiteExp (referenceLatticeCarrierWardExpDegree D)
        (((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) •
          referenceLatticeCarrierInteraction D 1 (fun p => P.adaptedPotentialFourier (pm p))) := by
    rw [← referenceLatticeCarrierInteraction_eq_smul]
    rfl
  unfold referenceLatticeCarrierGMT20WardInsertion
  rw [hexp, finiteExp, ← gaussianExpectationLinearMap_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_mul_assoc, smul_pow, smul_mul_assoc, map_smul, map_smul,
    gaussianExpectationLinearMap_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Each Ward moment series terminates and evaluates to the actual interacting insertion. -/
theorem referenceLatticeCarrierWardTwoSourceSeries_hasSum (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) :
    let v := fun p => P.adaptedPotentialFourier (pm p)
    let w := referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J A
    (∀ n, referenceLatticeCarrierWardExpDegree D ≤ n → coeff n w = 0) ∧
    HasSum (fun n => coeff n w * (P.bareQuartic : ℂ) ^ n)
      (referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol
        (((∏ i ∈ A, referenceLatticeTwoSourceEven D J i : Grassmann.Algebra.even _) :
          Grassmann.Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))))) := by
  intro v w
  set V := referenceLatticeCarrierInteraction D 1 v
  set Y : Grassmann.Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
    ((∏ i ∈ A, referenceLatticeTwoSourceEven D J i : Grassmann.Algebra.even _) :
      Grassmann.Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
  have hV := referenceLatticeCarrierInteraction_even_zeroScalar D 1 v
  have hcoeff (n : ℕ) : coeff n w =
      (n.factorial : ℂ)⁻¹ * (((P.wavefunction.val : ℂ)) ^ 2) ^ n *
        gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
          (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol) (V ^ n * Y) := by
    simp only [w, referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries, coeff_mk,
      twoSourceEvenMoment, gaussianExpectationLinearMap_apply]
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ← mul_assoc,
      (Commute.pow_left (hV.1.commute Y) n).eq]
    rfl
  have hzero (n : ℕ) (hn : referenceLatticeCarrierWardExpDegree D ≤ n) : coeff n w = 0 := by
    rw [hcoeff, referenceLatticeCarrierWardUnitInteraction_pow_eq_zero D v n hn, zero_mul,
      ← gaussianExpectationLinearMap_apply, map_zero, mul_zero]
  refine ⟨hzero, ?_⟩
  rw [referenceLatticeCarrierWardInsertion_eq_sum]
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun n => coeff n w * (P.bareQuartic : ℂ) ^ n)
    (s := Finset.range (referenceLatticeCarrierWardExpDegree D))
    (fun n hn => by rw [hzero n (by simpa using hn), zero_mul])
  convert hfin using 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hcoeff]
  push_cast
  ring

/-- The partition moment series is independent of the chosen sources. -/
theorem referenceLatticeCarrierWardTwoSourceSeries_empty (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (vol : ℝ) (hvol : vol ≠ 0) (v : (ℤ × ℤ) → ℂ)
    (J J' : Fin 2 → ReferenceDensityTorusSource) :
    referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J ∅ =
      referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J' ∅ := by
  ext n
  simp [referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
    twoSourceEvenMoment]

/-- The connected series evaluates to the normalized interacting insertion whenever
its reciprocal partition series converges absolutely at the coupling. -/
theorem referenceLatticeCarrierWardConnected_hasSum_of_inverse (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (J : Fin 2 → ReferenceDensityTorusSource)
    (hInv : PowerSeriesEval.AbsConv
      (referenceLatticeCarrierWardTwoSourceSeries P D vol hvol
        (fun p => P.adaptedPotentialFourier (pm p)) J ∅)⁻¹ (P.bareQuartic : ℂ)) :
    let w := referenceLatticeCarrierWardTwoSourceSeries P D vol hvol
      (fun p => P.adaptedPotentialFourier (pm p)) J
    let X := referenceLatticeCarrierSourceInsertion D (J 0)
    let Y := referenceLatticeCarrierSourceInsertion D (J 1)
    let W := referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol
    W 1 ≠ 0 ∧
    HasSum (fun r => coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) *
        (P.bareQuartic : ℂ) ^ r)
      (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2) := by
  intro w X Y W
  have h0 := referenceLatticeCarrierWardTwoSourceSeries_hasSum P D pm vol hvol J ∅
  have ha := referenceLatticeCarrierWardTwoSourceSeries_hasSum P D pm vol hvol J {0}
  have hb := referenceLatticeCarrierWardTwoSourceSeries_hasSum P D pm vol hvol J {1}
  have hab := referenceLatticeCarrierWardTwoSourceSeries_hasSum P D pm vol hvol J Finset.univ
  simp only [Finset.prod_empty, Finset.prod_singleton, Fin.prod_univ_two, Subalgebra.coe_one,
    Subalgebra.coe_mul] at h0 ha hb hab
  change _ ∧ HasSum _ (W 1) at h0
  change _ ∧ HasSum _ (W X) at ha
  change _ ∧ HasSum _ (W Y) at hb
  change _ ∧ HasSum _ (W (X * Y)) at hab
  have hw0 : constantCoeff (w ∅) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [w, referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
      twoSourceEvenMoment, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  exact PowerSeriesEval.connected_hasSum _ _ _ _ _ _ _ _ _ hw0
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ hab.1)
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ ha.1)
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ hb.1)
    (PowerSeriesEval.absConv_of_coeff_eq_zero _ _ h0.1) hab.2 ha.2 hb.2 h0.2 hInv

end TiltedIsing.Impl.RG
