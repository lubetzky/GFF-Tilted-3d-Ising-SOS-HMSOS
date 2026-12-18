-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicConnected
public import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Ward
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
import Mathlib.Tactic

/-! # Ward normalization on a general carrier -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

theorem referenceLatticeCarrierDensityFourier_mem (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeCarrierDensityFourier D ω p ∈
      pairHomogeneous (Fintype.card (ReferenceLatticeCarrierFieldMode D)) 1 :=
  bilinearForm_mem_pairHomogeneous _

theorem referenceLatticeCarrierSourceInsertion_mem (D : ReferenceLatticeCarrierDatum)
    (J : ReferenceDensityTorusSource) :
    referenceLatticeCarrierSourceInsertion D J ∈
      pairHomogeneous (Fintype.card (ReferenceLatticeCarrierFieldMode D)) 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (referenceLatticeCarrierDensityFourier_mem D _ _)

theorem referenceLatticeCarrierInteraction_mem (D : ReferenceLatticeCarrierDatum) (g : ℂ)
    (v : (ℤ × ℤ) → ℂ) : referenceLatticeCarrierInteraction D g v ∈
      pairHomogeneous (Fintype.card (ReferenceLatticeCarrierFieldMode D)) 2 := by
  unfold referenceLatticeCarrierInteraction
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  exact mul_mem_pairHomogeneous (d := 1) (e := 1)
    (referenceLatticeCarrierDensityFourier_mem D _ _)
    (referenceLatticeCarrierDensityFourier_mem D _ _)

theorem referenceLatticeTwoSourceEvenProduct_mem (D : ReferenceLatticeCarrierDatum)
    (J : Fin 2 → ReferenceDensityTorusSource) (v : (ℤ × ℤ) → ℂ)
    (A : Finset (Fin 2)) (n : ℕ) :
    ((Grassmann.Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode D))).val
      ((∏ i ∈ A, referenceLatticeTwoSourceEven D J i) *
        referenceLatticeInteractionEven D v ^ n)) ∈
      pairHomogeneous (Fintype.card (ReferenceLatticeCarrierFieldMode D)) (A.card + 2 * n) := by
  let val := (Grassmann.Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode D))).val
  have hA : ∀ A : Finset (Fin 2), val (∏ i ∈ A, referenceLatticeTwoSourceEven D J i) ∈
      pairHomogeneous (Fintype.card (ReferenceLatticeCarrierFieldMode D)) A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one]
      exact one_mem_pairHomogeneous _
    | insert a A ha ih =>
      rw [Finset.prod_insert ha, map_mul, Finset.card_insert_of_notMem ha, add_comm]
      exact mul_mem_pairHomogeneous (referenceLatticeCarrierSourceInsertion_mem D (J a)) ih
  rw [map_mul, map_pow]
  exact mul_mem_pairHomogeneous (hA A)
    (pow_mem_pairHomogeneous (referenceLatticeCarrierInteraction_mem D 1 v) n)

/-- The Ward two-source moment series on a carrier with Fourier potential sample `v`. -/
@[expose] noncomputable def referenceLatticeCarrierWardTwoSourceSeries
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (v : (ℤ × ℤ) → ℂ)
    (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) : PowerSeries ℂ :=
  LinkedCluster.momentSeries (fun A n => ((P.wavefunction.val : ℂ) ^ 2) ^ n *
    twoSourceEvenMoment (gaussianExpectationLinearMap
      (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
      (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol))
      (referenceLatticeTwoSourceEven D J) (referenceLatticeInteractionEven D v) A n) A

/-- The Ward connected coefficient has two covariance factors for its source
insertions and two more per interaction vertex. -/
theorem referenceLatticeCarrierWardConnectedSeries_coeff_of_volume
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (hv : D.volume = (vol : ℂ))
    (v : (ℤ × ℤ) → ℂ) (J : Fin 2 → ReferenceDensityTorusSource) (r : ℕ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let w := referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v J
    coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) =
      lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r *
        referenceLatticeCarrierPolarizedCoefficient D v J r := by
  intro lam w
  let Eref := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let xs := referenceLatticeTwoSourceEven D J
  let V := referenceLatticeInteractionEven D v
  let wr := LinkedCluster.momentSeries (twoSourceEvenMoment Eref xs V)
  let c : ℂ := lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2
  have hscale (A : Finset (Fin 2)) (n : ℕ) :
      twoSourceEvenMoment (gaussianExpectationLinearMap
        (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
        (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)) xs V A n =
        lam ^ (A.card + 2 * n) * twoSourceEvenMoment Eref xs V A n := by
    unfold twoSourceEvenMoment
    rw [gaussianExpectationLinearMap_apply, gaussianExpectationLinearMap_apply]
    exact gaussianExpectation_pairHomogeneous_scale _ _ _ _ lam
      (referenceLatticeCarrierGMT20WardGaussianKernel_inv_of_volume P D hvol hv)
      (referenceLatticeTwoSourceEvenProduct_mem D J v A n)
  have hw (A : Finset (Fin 2)) : w A = C (lam ^ A.card) * rescale c (wr A) := by
    ext n
    simp only [w, wr, referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
      coeff_C_mul, coeff_rescale, coeff_mk]
    rw [hscale]
    simp only [c, pow_add, mul_pow, ← pow_mul]
    ring
  have hw0 : constantCoeff (wr ∅) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [wr, LinkedCluster.momentSeries, coeff_mk, twoSourceEvenMoment, Finset.prod_empty,
      pow_zero, mul_one]
    change ((0 : ℕ).factorial : ℂ)⁻¹ * Eref 1 ≠ 0
    simp [Eref, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]
  have hT := referenceLatticeCarrierPolarizedCoefficient_two_eq_taylor D v J r
  dsimp only at hT
  rw [hT, hw, hw, hw, hw]
  have hcard0 : (∅ : Finset (Fin 2)).card = 0 := rfl
  have hcard1 : ({0} : Finset (Fin 2)).card = 1 := rfl
  have hcard2 : ({1} : Finset (Fin 2)).card = 1 := rfl
  have hcardU : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
  rw [hcard0, hcard1, hcard2, hcardU, pow_zero, map_one, one_mul,
    ← rescale_inv_of_constantCoeff c hw0]
  rw [show C (lam ^ 2) * rescale c (wr Finset.univ) * rescale c (wr ∅)⁻¹ -
      C (lam ^ 1) * rescale c (wr {0}) * (C (lam ^ 1) * rescale c (wr {1})) *
        (rescale c (wr ∅)⁻¹) ^ 2 =
      C (lam ^ 2) * rescale c (wr Finset.univ * (wr ∅)⁻¹ -
        wr {0} * wr {1} * ((wr ∅)⁻¹) ^ 2) by
    simp only [map_sub, map_mul, map_pow, pow_one]
    ring]
  rw [coeff_C_mul, coeff_rescale]
  ring

end TiltedIsing.Impl.RG
