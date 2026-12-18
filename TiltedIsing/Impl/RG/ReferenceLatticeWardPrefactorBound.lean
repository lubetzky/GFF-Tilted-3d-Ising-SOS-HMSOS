-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroTannery
import Mathlib.Tactic

/-! # Coefficient bounds with a prefactor -/

public section

open Classical PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A normalized series with a prefactored geometric bound has an inverse
with a geometric bound. The zeroth coefficient is handled by normalization. -/
theorem referenceLattice_normalizedSeries_inv_coeff_bound_of_prefactor
    (F : PowerSeries ℂ) (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (h0 : constantCoeff F = 1)
    (hF : ∀ n, ‖coeff n F‖ ≤ A * D ^ n) (n : ℕ) :
    ‖coeff n F⁻¹‖ ≤ (2 * (A * D)) ^ n := by
  apply referenceLattice_normalizedSeries_inv_coeff_bound F (A * D) (by positivity) h0
  intro k
  by_cases hk : k = 0
  · subst k
    simp [coeff_zero_eq_constantCoeff_apply, h0]
  · have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    calc
      ‖coeff k F‖ ≤ A * D ^ k := hF k
      _ ≤ A ^ k * D ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD _)
        exact le_self_pow₀ hA hk
      _ = (A * D) ^ k := by rw [mul_pow]

/-- The prefactors in two coefficient bounds multiply under convolution. -/
theorem referenceLattice_series_mul_coeff_bound_of_prefactors
    (F G : PowerSeries ℂ) (A B D E : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hF : ∀ n, ‖coeff n F‖ ≤ A * D ^ n)
    (hG : ∀ n, ‖coeff n G‖ ≤ B * E ^ n) (n : ℕ) :
    ‖coeff n (F * G)‖ ≤ A * B * (2 * (D + E)) ^ n := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, A * B * (D + E) ^ n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro x hx
      have hxsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      calc
        ‖coeff x.1 F * coeff x.2 G‖ ≤ (A * D ^ x.1) * (B * E ^ x.2) :=
          (norm_mul _ _).le.trans (mul_le_mul (hF _) (hG _) (norm_nonneg _)
            (mul_nonneg hA (pow_nonneg hD _)))
        _ ≤ A * B * ((D + E) ^ x.1 * (D + E) ^ x.2) := by
          have h₁ : D ^ x.1 ≤ (D + E) ^ x.1 := by gcongr; linarith
          have h₂ : E ^ x.2 ≤ (D + E) ^ x.2 := by gcongr; linarith
          nlinarith [mul_nonneg hA hB,
            mul_nonneg (pow_nonneg hD x.1) (sub_nonneg.mpr h₂),
            mul_nonneg (sub_nonneg.mpr h₁) (pow_nonneg (add_nonneg hD hE) x.2)]
        _ = A * B * (D + E) ^ n := by rw [← pow_add, hxsum]
    _ = (n + 1 : ℝ) * (A * B * (D + E) ^ n) := by simp
    _ ≤ 2 ^ n * (A * B * (D + E) ^ n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    _ = A * B * (2 * (D + E)) ^ n := by rw [mul_pow]; ring

/-- The connected combination retains the separate prefactors of its source
series. This permits volume decay in source insertions to survive the estimate. -/
theorem referenceLattice_connectedSeries_coeff_bound_of_prefactors
    (F G H J : PowerSeries ℂ) (A B C E D : ℝ)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (h0 : constantCoeff F = 1)
    (hF : ∀ n, ‖coeff n F‖ ≤ A * D ^ n)
    (hG : ∀ n, ‖coeff n G‖ ≤ B * D ^ n)
    (hH : ∀ n, ‖coeff n H‖ ≤ C * D ^ n)
    (hJ : ∀ n, ‖coeff n J‖ ≤ E * D ^ n) (n : ℕ) :
    ‖coeff n (G * F⁻¹ - H * J * (F⁻¹) ^ 2)‖ ≤
      B * (2 * (D + 2 * (A * D))) ^ n +
      C * E * (2 * (2 * (D + D) + 2 * (2 * (A * D) + 2 * (A * D)))) ^ n := by
  have hi : ∀ n, ‖coeff n F⁻¹‖ ≤ 1 * (2 * (A * D)) ^ n := by
    intro k
    simpa using referenceLattice_normalizedSeries_inv_coeff_bound_of_prefactor F A D hA hD h0 hF k
  have hg := referenceLattice_series_mul_coeff_bound_of_prefactors G F⁻¹ B 1 D
    (2 * (A * D)) hB (by norm_num) hD (by positivity) hG hi n
  have hh := referenceLattice_series_mul_coeff_bound_of_prefactors H J C E D D
    hC hE hD hD hH hJ
  have hii := referenceLattice_series_mul_coeff_bound_of_prefactors F⁻¹ F⁻¹ 1 1
    (2 * (A * D)) (2 * (A * D)) (by norm_num) (by norm_num)
    (by positivity) (by positivity) hi hi
  have hp := referenceLattice_series_mul_coeff_bound_of_prefactors (H * J) (F⁻¹ * F⁻¹)
    (C * E) (1 * 1) (2 * (D + D)) (2 * (2 * (A * D) + 2 * (A * D)))
    (mul_nonneg hC hE) (by norm_num) (by positivity) (by positivity) hh hii n
  rw [map_sub]
  calc
    _ ≤ ‖coeff n (G * F⁻¹)‖ + ‖coeff n (H * J * (F⁻¹) ^ 2)‖ := norm_sub_le _ _
    _ ≤ _ := by
      apply add_le_add
      · simpa using hg
      · simpa only [pow_two, mul_one] using hp

/-- Inverse-volume bounds on the two-source series and one one-source
series cancel the volume normalization of the finite Ward coefficient. -/
theorem referenceLatticeWardZeroTransfer_finite_bound_of_prefactors
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (A C E F D : ℝ) (hA : 1 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hD : 0 ≤ D)
    (h0 : constantCoeff (referenceLatticeCarrierWardTwoSourceSeries P
      (referenceLatticeDatum χ B hB N) (referenceLatticeVolume B)
      (referenceLatticeVolume_pos B hB).ne'
      (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
      (referenceLatticeZeroTransferSources ω) ∅) = 1)
    (hs : let W := (referenceLatticeCarrierWardTwoSourceSeries P
        (referenceLatticeDatum χ B hB N) (referenceLatticeVolume B)
        (referenceLatticeVolume_pos B hB).ne'
        (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p))
        (referenceLatticeZeroTransferSources ω))
      (∀ n, ‖coeff n (W ∅)‖ ≤ A * D ^ n) ∧
      (∀ n, ‖coeff n (W Finset.univ)‖ ≤ (C / referenceLatticeVolume B) * D ^ n) ∧
      (∀ n, ‖coeff n (W {0})‖ ≤ (E / referenceLatticeVolume B) * D ^ n) ∧
      (∀ n, ‖coeff n (W {1})‖ ≤ F * D ^ n)) (n : ℕ) :
    ‖referenceLatticeWardZeroTransferCoefficient P χ B hB N ω n‖ ≤
      C * (2 * (D + 2 * (A * D))) ^ n +
      E * F * (2 * (2 * (D + D) + 2 * (2 * (A * D) + 2 * (A * D)))) ^ n := by
  have hv := referenceLatticeVolume_pos B hB
  have h := referenceLattice_connectedSeries_coeff_bound_of_prefactors _ _ _ _
    A (C / referenceLatticeVolume B) (E / referenceLatticeVolume B) F D
    hA (div_nonneg hC hv.le) (div_nonneg hE hv.le) hF hD h0
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 n
  unfold referenceLatticeWardZeroTransferCoefficient
  dsimp only
  rw [norm_mul, show (referenceLatticeDatum χ B hB N).volume =
    (referenceLatticeVolume B : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hv]
  calc
    _ ≤ referenceLatticeVolume B * _ := mul_le_mul_of_nonneg_left h hv.le
    _ = _ := by field_simp

end TiltedIsing.Impl.RG
