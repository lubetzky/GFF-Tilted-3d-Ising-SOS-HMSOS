-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardNormalization
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardModulation
import Mathlib.Tactic

/-! # Exact modulation of unnormalized mixed Ward insertions -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The source-free carrier Gaussian integral with an unnormalized interacting insertion
at an arbitrary complex coupling. -/
@[expose] noncomputable def referenceLatticeCarrierWardInsertion
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ :=
  gaussianExpectation (referenceLatticeCarrierFullKernel D) (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (grassmannExp (referenceLatticeCarrierInteraction D g v)
      (referenceLatticeCarrierInteraction_even_zeroScalar D g v).1
      (referenceLatticeCarrierInteraction_even_zeroScalar D g v).2 * Y)

/-- The two mixed marks have opposite transfer labels and opposite chirality. -/
@[expose] noncomputable def referenceLatticeCarrierWardMixedInsertion
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (k : ℤ × ℤ) (ω : Bool) : ℂ :=
  referenceLatticeCarrierWardInsertion D g v
    (referenceLatticeCarrierDensityFourier D ω k *
      referenceLatticeCarrierDensityFourier D (!ω) (-k))

/-- The modewise character on the minus chiral Grassmann coordinates. -/
@[expose] noncomputable def referenceLatticeCarrierModulationWeight
    (D : ReferenceLatticeCarrierDatum) (σ : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ :=
  if (referenceLatticeCarrierDecode D i).1 = false then
    referenceDensityMomentumCharacter σ (referenceLatticeCarrierDecode D i).2.val else 1

private theorem referenceLatticeCarrierModulationWeight_ne_zero
    (D : ReferenceLatticeCarrierDatum) (σ : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    referenceLatticeCarrierModulationWeight D σ i ≠ 0 := by
  unfold referenceLatticeCarrierModulationWeight
  split_ifs
  · exact referenceDensityMomentumCharacter_ne_zero _ _
  · exact one_ne_zero

/-- Pair scaling on the finite carrier multiplies each density by the character of its
transfer in the minus chiral sector. -/
theorem referenceLatticeCarrierPairScaling_densityFourier
    (D : ReferenceLatticeCarrierDatum) (σ : ℝ × ℝ) (ω : Bool) (p : ℤ × ℤ) :
    grassmannPairScaling (referenceLatticeCarrierModulationWeight D σ)
        (referenceLatticeCarrierDensityFourier D ω p) =
      referenceDensityModulationFactor σ ω p • referenceLatticeCarrierDensityFourier D ω p := by
  unfold referenceLatticeCarrierDensityFourier bilinearForm
  simp only [map_sum, map_smul, grassmannPairScaling_pair, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold referenceLatticeCarrierDensityMatrix
  dsimp only
  split_ifs with h
  · obtain ⟨ha, hb, hp⟩ := h
    have hμ : referenceLatticeCarrierModulationWeight D σ i *
        (referenceLatticeCarrierModulationWeight D σ j)⁻¹ =
          referenceDensityModulationFactor σ ω p := by
      unfold referenceLatticeCarrierModulationWeight referenceDensityModulationFactor
      rw [ha, hb]
      cases ω
      · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← hp]
        unfold referenceDensityMomentumCharacter
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      · simp
    rw [hμ]
    ring
  · simp

/-- Pair scaling transports the oriented interaction to the shifted Fourier sample. -/
theorem referenceLatticeCarrierPairScaling_interaction (D : ReferenceLatticeCarrierDatum)
    (σ : ℝ × ℝ) (g : ℂ) (v : ℤ × ℤ → ℂ) :
    grassmannPairScaling (referenceLatticeCarrierModulationWeight D σ)
        (referenceLatticeCarrierInteraction D g v) =
      referenceLatticeCarrierInteraction D g (referenceDensityModulatedSample σ v) := by
  unfold referenceLatticeCarrierInteraction
  simp only [map_sum, map_smul, map_mul, referenceLatticeCarrierPairScaling_densityFourier,
    referenceDensityModulationFactor, Bool.true_eq_false, ↓reduceIte, one_smul, mul_smul_comm,
    smul_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  unfold referenceDensityModulatedSample
  ring

/-- Exact modulation of the evaluated mixed insertion for any complex coupling.
The covariance is diagonal on the retained carrier, so the pair scaling leaves its
Gaussian expectation unchanged. -/
theorem referenceLatticeCarrierWardMixedInsertion_eq_modulated
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : ℤ × ℤ → ℂ)
    (k : ℤ × ℤ) (ω : Bool) (σ : ℝ × ℝ) :
    referenceLatticeCarrierWardMixedInsertion D g v k ω =
      (referenceDensityModulationFactor σ ω k *
        referenceDensityModulationFactor σ (!ω) (-k)) *
        referenceLatticeCarrierWardMixedInsertion D g (referenceDensityModulatedSample σ v) k ω := by
  let θ := grassmannPairScaling (referenceLatticeCarrierModulationWeight D σ)
  let K := referenceLatticeCarrierFullKernel D
  let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let I := referenceLatticeCarrierInteraction D g v
  let I' := referenceLatticeCarrierInteraction D g (referenceDensityModulatedSample σ v)
  let X := referenceLatticeCarrierDensityFourier D ω k
  let Y := referenceLatticeCarrierDensityFourier D (!ω) (-k)
  let q := (Finset.univ : Finset (Finset (Fin (2 * Fintype.card
    (ReferenceLatticeCarrierFieldMode D))))).card + 1
  have hK : K⁻¹ = Matrix.diagonal (fun i =>
      D.volume * D.multiplier (referenceLatticeCarrierDecode D i).1
        (referenceLatticeCarrierDecode D i).2) := by
    have h := congrArg Matrix.transpose (referenceLatticeCarrierFullKernel_inv_transpose D)
    rwa [Matrix.transpose_transpose, referenceLatticeCarrierFullCovariance, Matrix.diagonal_transpose] at h
  have hpow (n : ℕ) : I ^ n * (X * Y) ∈ pairHomogeneous _ (2 * n + (1 + 1)) :=
    mul_mem_pairHomogeneous (pow_mem_pairHomogeneous
      (referenceLatticeCarrierInteraction_mem D g v) n)
      (mul_mem_pairHomogeneous (referenceLatticeCarrierDensityFourier_mem D ω k)
        (referenceLatticeCarrierDensityFourier_mem D (!ω) (-k)))
  have h (n : ℕ) : E (I ^ n * (X * Y)) =
      (referenceDensityModulationFactor σ ω k * referenceDensityModulationFactor σ (!ω) (-k)) *
        E (I' ^ n * (X * Y)) := by
    have hm := gaussianExpectation_pairScaling K (referenceLatticeCarrierFullKernelDet_ne_zero D)
      _ hK (referenceLatticeCarrierModulationWeight D σ)
      (referenceLatticeCarrierModulationWeight_ne_zero D σ) (hpow n)
    change gaussianExpectation K _ (θ _) = gaussianExpectation K _ _ at hm
    rw [← gaussianExpectationLinearMap_apply, ← gaussianExpectationLinearMap_apply] at hm
    rw [← hm]
    simp only [map_mul, map_pow, θ, I, X, Y, referenceLatticeCarrierPairScaling_interaction,
      referenceLatticeCarrierPairScaling_densityFourier, smul_mul_assoc, mul_smul_comm,
      smul_smul, map_smul, smul_eq_mul]
    rw [mul_comm (referenceDensityModulationFactor σ (!ω) (-k))
      (referenceDensityModulationFactor σ ω k)]
  unfold referenceLatticeCarrierWardMixedInsertion referenceLatticeCarrierWardInsertion grassmannExp
  change gaussianExpectation K _ (finiteExp q I * (X * Y)) = _
  simp only [← gaussianExpectationLinearMap_apply, finiteExp, Finset.sum_mul,
    smul_mul_assoc, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [show gaussianExpectationLinearMap K _ (I ^ n * (X * Y)) = E (I ^ n * (X * Y)) from rfl, h]
  change _ = (referenceDensityModulationFactor σ ω k * referenceDensityModulationFactor σ (!ω) (-k)) *
    ((n.factorial : ℂ)⁻¹ * E (I' ^ n * (X * Y)))
  ring

end TiltedIsing.Impl.RG
