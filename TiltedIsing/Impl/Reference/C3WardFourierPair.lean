-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairDensityFourier
import all TiltedIsing.Impl.RG.ReferenceLatticeWardFourierInversion
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import Mathlib.Tactic

/-! # Momentum conservation for the complex two-label Ward pairing -/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private noncomputable def wardInsertionLinear (D : ReferenceLatticeCarrierDatum)
    (u : ℂ) (v : (ℤ × ℤ) → ℂ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) →ₗ[ℂ] ℂ :=
  (gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)).comp
    (LinearMap.mulLeft ℂ (grassmannExp (referenceLatticeCarrierInteraction D u v)
      (referenceLatticeCarrierInteraction_even_zeroScalar D u v).1
      (referenceLatticeCarrierInteraction_even_zeroScalar D u v).2))

private theorem wardInsertionLinear_apply (D : ReferenceLatticeCarrierDatum)
    (u : ℂ) (v : (ℤ × ℤ) → ℂ) (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    wardInsertionLinear D u v Y = referenceLatticeCarrierWardInsertion D u v Y := by
  simp only [wardInsertionLinear, referenceLatticeCarrierWardInsertion, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, gaussianExpectationLinearMap_apply]

private theorem wardInsertion_eq_zero_of_transfer
    (D : ReferenceLatticeCarrierDatum) (u : ℂ) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (F : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
    (hF : F ∈ pairHomogeneous _ m) (k : ℤ × ℤ) (hk : k ≠ 0)
    (hchar : ∀ σ, grassmannPairScaling (referenceLatticeWardTranslationWeight D σ) F =
      referenceDensityMomentumCharacter σ k • F) :
    referenceLatticeCarrierWardInsertion D u v F = 0 := by
  let σ : ℝ × ℝ := ((k.1 : ℝ), (k.2 : ℝ))
  let t := referenceLatticeWardTranslationWeight D σ
  let K := referenceLatticeCarrierFullKernel D
  let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let I := referenceLatticeCarrierInteraction D u v
  have hI : grassmannPairScaling t I = I := referenceLatticeWardTranslation_interaction D σ u v
  have hIm : I ∈ pairHomogeneous _ 2 := referenceLatticeCarrierInteraction_mem D u v
  have hK : K⁻¹ = Matrix.diagonal (fun i =>
      D.volume * D.multiplier (referenceLatticeCarrierDecode D i).1
        (referenceLatticeCarrierDecode D i).2) := by
    have h := congrArg Matrix.transpose (referenceLatticeCarrierFullKernel_inv_transpose D)
    rwa [Matrix.transpose_transpose, referenceLatticeCarrierFullCovariance, Matrix.diagonal_transpose] at h
  have ht (i) : t i ≠ 0 := referenceDensityMomentumCharacter_ne_zero _ _
  have hpos : 0 < (k.1 : ℝ) * k.1 + (k.2 : ℝ) * k.2 := by
    by_cases h₁ : k.1 = 0
    · have h₂ : k.2 ≠ 0 := fun h₂ => hk (Prod.ext h₁ h₂)
      have h₂' : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h₂
      nlinarith [mul_self_pos.mpr h₂', mul_self_nonneg (k.1 : ℝ)]
    · have h₁' : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h₁
      nlinarith [mul_self_pos.mpr h₁', mul_self_nonneg (k.2 : ℝ)]
  have hne : referenceDensityMomentumCharacter σ k ≠ 1 := by
    intro h
    have hn := referenceDensityMomentumCharacter_norm σ k
    rw [h, norm_one] at hn
    exact (Real.one_lt_exp_iff.mpr hpos).ne' hn.symm
  have hpow (n : ℕ) : E (I ^ n * F) = 0 := by
    have h := gaussianExpectation_pairScaling K
      (referenceLatticeCarrierFullKernelDet_ne_zero D) _ hK t ht
      (mul_mem_pairHomogeneous (pow_mem_pairHomogeneous hIm n) hF)
    rw [map_mul, map_pow, hI, hchar σ, mul_smul_comm,
      ← gaussianExpectationLinearMap_apply, map_smul, smul_eq_mul] at h
    simp only [← gaussianExpectationLinearMap_apply] at h
    change referenceDensityMomentumCharacter σ k * E (I ^ n * F) = E (I ^ n * F) at h
    have hz : (referenceDensityMomentumCharacter σ k - 1) * E (I ^ n * F) = 0 := by
      rw [sub_mul, h, one_mul, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  unfold referenceLatticeCarrierWardInsertion grassmannExp finiteExp
  simp only [← gaussianExpectationLinearMap_apply, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro n _
  change _ • E (I ^ n * F) = 0
  rw [hpow, smul_zero]

private theorem wardPair_densityFourier_eq_zero
    (D : ReferenceLatticeCarrierDatum) (u : ℂ) (v : (ℤ × ℤ) → ℂ)
    (a b : Bool) (p q : ℤ × ℤ) (hp : p + q ≠ 0) :
    referenceLatticeWardPairing (wardInsertionLinear D u v)
      (referenceLatticeCarrierDensityFourier D a p) (referenceLatticeCarrierDensityFourier D b q) =
      0 := by
  let X := referenceLatticeCarrierDensityFourier D a p
  let Y := referenceLatticeCarrierDensityFourier D b q
  let W := referenceLatticeCarrierWardInsertion D u v
  have hx : X ∈ pairHomogeneous _ 1 := referenceLatticeCarrierDensityFourier_mem D _ _
  have hy : Y ∈ pairHomogeneous _ 1 := referenceLatticeCarrierDensityFourier_mem D _ _
  have hxy : W (X * Y) = 0 := by
    apply wardInsertion_eq_zero_of_transfer D u v _ (mul_mem_pairHomogeneous hx hy) _ hp
    intro σ
    rw [map_mul, referenceLatticeWardTranslation_densityFourier, referenceLatticeWardTranslation_densityFourier,
      smul_mul_smul_comm, referenceLatticeWardTranslationCharacter_add]
  have hprod : W X * W Y = 0 := by
    by_cases h : p = 0
    · have hq : q ≠ 0 := by simpa [h] using hp
      have hY : W Y = 0 := wardInsertion_eq_zero_of_transfer D u v _ hy _ hq
        (fun σ => referenceLatticeWardTranslation_densityFourier D σ b q)
      rw [hY, mul_zero]
    · have hX : W X = 0 := wardInsertion_eq_zero_of_transfer D u v _ hx _ h
        (fun σ => referenceLatticeWardTranslation_densityFourier D σ a p)
      rw [hX, zero_mul]
  rw [referenceLatticeWardPairing, wardInsertionLinear_apply, wardInsertionLinear_apply,
    wardInsertionLinear_apply, wardInsertionLinear_apply]
  change W (X * Y) / W 1 - W X * W Y / (W 1)^2 = 0
  rw [hxy, hprod, zero_div, zero_div, sub_zero]

/-- The connected Fourier readout at a pair of opposite periodic labels,
with a separate chirality in each slot. -/
noncomputable def packet7C3WardTransferCoefficient (D : ReferenceLatticeCarrierDatum)
    (u : ℂ) (v : (ℤ × ℤ) → ℂ) (ω₁ ω₂ : Bool) (k : ℤ × ℤ) : ℂ :=
  let J : Fin 2 → ReferenceDensityTorusSource :=
    fun i => if i = 0 then {⟨ω₁, k, 1⟩} else {⟨ω₂, -k, 1⟩}
  let M A := referenceLatticeCarrierWardInsertion D u v
    (referenceLatticeCarrierHigherSourceProduct D J A)
  referenceTorus_terminalCoefficient M (M ∅)

private theorem wardPair_densityFourier_opposite
    (D : ReferenceLatticeCarrierDatum) (u : ℂ) (v : (ℤ × ℤ) → ℂ)
    (a b : Bool) (k : ℤ × ℤ) :
    referenceLatticeWardPairing (wardInsertionLinear D u v)
      (referenceLatticeCarrierDensityFourier D a k) (referenceLatticeCarrierDensityFourier D b (-k)) =
      packet7C3WardTransferCoefficient D u v a b k := by
  rw [packet7C3WardTransferCoefficient, referenceLatticeTerminalCoefficient_two,
    referenceLatticeWardPairing]
  simp only [wardInsertionLinear_apply, referenceLatticeCarrierHigherSourceProduct, Finset.prod_empty,
    Finset.prod_singleton, Subalgebra.coe_one, Fin.prod_univ_two, Subalgebra.coe_mul,
    Fin.isValue, ite_true, ite_eq_left (rfl : (0 : Fin 2) = 0),
    ite_eq_right (show (1 : Fin 2) ≠ 0 from by decide),
    referenceLatticeCarrierSourceInsertion, Finset.sum_singleton, one_smul]

/-- A pair of independent test sums collapses to one periodic momentum loop.
The connected subtraction and both source labels are retained. -/
theorem packet7C3WardConnectedPair_eq_transferSum
    (D : ReferenceLatticeCarrierDatum) (u : ℂ) (v : (ℤ × ℤ) → ℂ)
    (ω₁ ω₂ : Bool) (S : Finset (ℤ × ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (a b : (ℤ × ℤ) → ℂ) :
    let W := referenceLatticeCarrierWardInsertion D u v
    let X := ∑ k ∈ S, a k • referenceLatticeCarrierDensityFourier D ω₁ k
    let Y := ∑ k ∈ S, b k • referenceLatticeCarrierDensityFourier D ω₂ k
    W (X * Y) / W 1 - (W X / W 1) * (W Y / W 1) =
      ∑ k ∈ S, (a k * b (-k)) * packet7C3WardTransferCoefficient D u v ω₁ ω₂ k := by
  intro W X Y
  let E := wardInsertionLinear D u v
  have h : W (X * Y) / W 1 - (W X / W 1) * (W Y / W 1) =
      referenceLatticeWardPairing E X Y := by
    simp only [referenceLatticeWardPairing, E, wardInsertionLinear_apply, W, div_mul_div_comm, pow_two]
  rw [h, referenceLatticeWardPairing_sum_left]
  apply Finset.sum_congr rfl
  intro k hk
  rw [referenceLatticeWardPairing_sum_right, Finset.sum_eq_single_of_mem (-k) (hS k hk)]
  · rw [mul_assoc, wardPair_densityFourier_opposite]
  · intro j _ hj
    rw [wardPair_densityFourier_eq_zero D u v ω₁ ω₂ k j
      (fun hz => hj (eq_neg_of_add_eq_zero_right hz)), mul_zero]

end TiltedIsing.Impl.Reference
