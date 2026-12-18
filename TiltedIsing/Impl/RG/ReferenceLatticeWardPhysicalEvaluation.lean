-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardCarrierModulation
public import TiltedIsing.Impl.RG.ReferenceLatticeWardEvaluation
import Mathlib.Tactic

/-! # The actual bare-coupling Ward series evaluated on the unit carrier -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The finite mixed marks with the same order and transfer convention as the square Ward
series. -/
@[expose] def referenceLatticeWardTransferSources (k : ℤ × ℤ) (ω : Bool) :
    Fin 2 → ReferenceDensityTorusSource :=
  fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩}

private theorem referenceLatticeWardTwoSourceSeries_coeff_mul_pow
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (hv : D.volume = (vol : ℂ))
    (v : (ℤ × ℤ) → ℂ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2))
    (g : ℂ) (n : ℕ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let Y := (↑(∏ i ∈ A, referenceLatticeTwoSourceEven D J i) :
      Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
    let I := referenceLatticeCarrierInteraction D 1 v
    let c := (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) * g
    coeff n (referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J A) * g ^ n =
      lam ^ A.card * ((n.factorial : ℂ)⁻¹ * c ^ n *
        gaussianExpectation (referenceLatticeCarrierFullKernel D)
          (referenceLatticeCarrierFullKernelDet_ne_zero D) (I ^ n * Y)) := by
  intro lam Y I c
  simp only [referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
    coeff_mk, twoSourceEvenMoment, gaussianExpectationLinearMap_apply]
  have hs := gaussianExpectation_pairHomogeneous_scale
    (referenceLatticeCarrierFullKernel D) (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol) lam
    (referenceLatticeCarrierGMT20WardGaussianKernel_inv_of_volume P D hvol hv)
    (referenceLatticeTwoSourceEvenProduct_mem D J v A n)
  simp only [Subalgebra.coe_val] at hs
  rw [hs]
  change (n.factorial : ℂ)⁻¹ * (((P.wavefunction.val : ℂ) ^ 2) ^ n *
    (lam ^ (A.card + 2 * n) *
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D) (Y * I ^ n))) * g ^ n = _
  have hYI : Commute I Y := (referenceLatticeCarrierInteraction_even_zeroScalar D 1 v).1.commute Y
  rw [← (hYI.pow_left n).eq]
  simp only [c, pow_add, mul_pow, ← pow_mul]
  ring

private theorem referenceLatticeWardInsertion_eq_finiteSum
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    referenceLatticeCarrierWardInsertion D g v Y =
      ∑ n ∈ Finset.range (referenceLatticeCarrierWardExpDegree D), (n.factorial : ℂ)⁻¹ * g ^ n *
        gaussianExpectation (referenceLatticeCarrierFullKernel D)
          (referenceLatticeCarrierFullKernelDet_ne_zero D)
            (referenceLatticeCarrierInteraction D 1 v ^ n * Y) := by
  unfold referenceLatticeCarrierWardInsertion
  have hF :
      grassmannExp (referenceLatticeCarrierInteraction D g v)
        (referenceLatticeCarrierInteraction_even_zeroScalar D g v).1
        (referenceLatticeCarrierInteraction_even_zeroScalar D g v).2 =
      finiteExp (referenceLatticeCarrierWardExpDegree D) (referenceLatticeCarrierInteraction D g v) := rfl
  rw [hF, referenceLatticeCarrierInteraction_eq_smul D v g]
  simp only [← gaussianExpectationLinearMap_apply, finiteExp, smul_pow, smul_smul, Finset.sum_mul,
    smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

/-- Evaluation of the actual Ward moment series at arbitrary complex bare coupling. The pair
normalization contributes (lambda^{|A|}) to the sources and transports the coupling to
(lambda^2 Z^2 g). The theorem covers the two-source insertion and the vacuum. -/
theorem referenceLatticeCarrierWardTwoSourceSeries_tsum_eq_unitCarrier
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (hv : D.volume = (vol : ℂ))
    (v : (ℤ × ℤ) → ℂ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) (g : ℂ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let Y := (↑(∏ i ∈ A, referenceLatticeTwoSourceEven D J i) :
      Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
    (∑' n, coeff n (referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J A) * g ^ n) =
      lam ^ A.card * referenceLatticeCarrierWardInsertion D
        ((lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) * g) v Y := by
  intro lam Y
  let c := lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2 * g
  let I := referenceLatticeCarrierInteraction D 1 v
  let W := referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J A
  let E := gaussianExpectation (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  have hterm (n : ℕ) : coeff n W * g ^ n =
      lam ^ A.card * ((n.factorial : ℂ)⁻¹ * c ^ n * E (I ^ n * Y)) :=
    referenceLatticeWardTwoSourceSeries_coeff_mul_pow P D vol hvol hv v J A g n
  have hzero (n : ℕ) (hn : n ∉ Finset.range (referenceLatticeCarrierWardExpDegree D)) :
      coeff n W * g ^ n = 0 := by
    rw [hterm, referenceLatticeCarrierWardUnitInteraction_pow_eq_zero D v n (by simpa using hn),
      zero_mul]
    have hE : E 0 = 0 := by
      dsimp only [E]
      rw [← gaussianExpectationLinearMap_apply, map_zero]
    rw [hE, mul_zero, mul_zero]
  change (∑' n, coeff n W * g ^ n) = lam ^ A.card * referenceLatticeCarrierWardInsertion D c v Y
  rw [tsum_eq_sum hzero, referenceLatticeWardInsertion_eq_finiteSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => hterm n

/-- The unit carrier's vacuum insertion equals the actual partition at empty source. -/
theorem referenceLatticeCarrierWardInsertion_one
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierWardInsertion D g v 1 = referenceLatticeCarrierPartition D g v ∅ := by
  unfold referenceLatticeCarrierWardInsertion referenceLatticeCarrierPartition
  rw [mul_one]
  congr 1
  simp [grassmannExp, referenceLatticeCarrierInsertion, referenceLatticeCarrierSourceInsertion]

/-- The unnormalized physical Ward insertion is the evaluation of the mixed moment series
after applying the fixed pair normalization and bare-coupling conversion. -/
theorem referenceLatticeCarrierWardMixedSeries_tsum_eq_unitCarrier
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (hv : D.volume = (vol : ℂ))
    (v : (ℤ × ℤ) → ℂ) (k : ℤ × ℤ) (ω : Bool) (g : ℂ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    (∑' n, coeff n (referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v
      (referenceLatticeWardTransferSources k ω) Finset.univ) * g ^ n) =
      lam ^ 2 * referenceLatticeCarrierWardMixedInsertion D
        ((lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) * g) v k ω := by
  intro lam
  rw [referenceLatticeCarrierWardTwoSourceSeries_tsum_eq_unitCarrier P D vol hvol hv]
  simp only [Fin.prod_univ_two, Subalgebra.coe_mul, referenceLatticeTwoSourceEven,
    referenceLatticeWardTransferSources, Fin.isValue, ite_true,
    Fin.reduceEq, ite_false, referenceLatticeCarrierSourceInsertion, Finset.sum_singleton, one_smul,
    Finset.card_univ, Fintype.card_fin, referenceLatticeCarrierWardMixedInsertion]
  have h := (bilinearForm_commute (referenceLatticeCarrierDensityMatrix D (!ω) (-k))
    (referenceLatticeCarrierDensityFourier D ω k)).eq
  rw [show referenceLatticeCarrierDensityFourier D (!ω) (-k) *
    referenceLatticeCarrierDensityFourier D ω k = _ from h]
  rfl

/-- The volume-normalized covariance factor gives exactly the inverse discriminant
as the unit-carrier coupling multiplier. -/
theorem referenceLatticeWardCouplingMultiplier_eq (P : GMT20WardTorusParameters) :
    ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹ ^ 2 *
        (P.wavefunction.val : ℂ) ^ 2 = ((P.discriminant.val : ℂ))⁻¹ := by
  have hZ : (P.wavefunction.val : ℂ) ≠ 0 := by exact_mod_cast P.wavefunction.property.ne'
  have hΔ := P.discriminant.property
  have hs : ((Real.sqrt P.discriminant.val : ℝ) : ℂ) ^ 2 = (P.discriminant.val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ.le]
  have hs0 : (P.discriminant.val : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  push_cast
  rw [inv_pow, mul_pow, hs]
  field_simp

end TiltedIsing.Impl.RG
