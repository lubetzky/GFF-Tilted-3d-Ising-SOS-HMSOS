-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroSeriesBound
public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicParity
import Mathlib.Tactic

/-! # Parity of ultraviolet Ward coefficients -/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Every even-order polarized zero-transfer coefficient vanishes after
ultraviolet removal on each lattice in a compact admissible shape family. -/
theorem referenceLatticePolarizedZeroTransfer_even_tendsto_zero
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    (ω : Bool) (r : ℕ) (hr : Even r) (v : (ℤ × ℤ) → ℂ)
    (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1) :
    Tendsto (fun N => referenceLatticePolarizedZeroTransfer
      (referenceLatticeDatum χ (a • S) hB N) v ω r) atTop (𝓝 0) := by
  have hs := referenceLatticePolarizedZeroTransfer_harmonic_separation
    χ K hK hdet hvol S hS a ha hB ω r v hv hv0
  have hz : ∀ᶠ N : ℕ in atTop, referenceLatticePolarizedZeroTransfer
      (referenceLatticeDatum χ (a • S) hB N) referenceLatticeHarmonicSample ω r = 0 := by
    filter_upwards [referenceLatticeCarrier_zero_mem_differenceSet_eventually χ (a • S) hB]
      with N hN
    rw [referenceLatticePolarizedZeroTransfer_harmonic_identity χ (a • S) hB N ω r hN,
      referenceLatticeHarmonicSeries_logDerivative_even_coeff _ _ _ _ _ _ hr]
  exact hs.congr' (by filter_upwards [hz] with N hN; simp [hN])

/-- For the Gaussian Ward potential the even-order coefficient limits vanish. -/
theorem referenceLatticeWardZeroTransferCoefficient_even_tendsto_zero
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    (ω : Bool) (r : ℕ) (hr : Even r) :
    Tendsto (fun N => referenceLatticeWardZeroTransferCoefficient P χ (a • S) hB N ω r)
      atTop (𝓝 0) := by
  have ht := referenceLatticePolarizedZeroTransfer_even_tendsto_zero χ K hK hdet hvol
    S hS a ha hB ω r hr (referenceLatticeGaussianSample (a • S))
    (referenceLatticeGaussianSample_summable _ hB) (referenceLatticeGaussianSample_zero _)
  have ht' := ht.const_mul
    (((((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) ^ 2) *
      (((((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) ^ 2) *
        (P.wavefunction.val : ℂ) ^ 2) ^ r)
  simp only [mul_zero] at ht'
  apply ht'.congr
  intro N
  rw [referenceLatticeWardZeroTransferCoefficient_eq_polarized]
  have hv : referenceLatticeGaussianSample (a • S) =
      (fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum (a • S) p)) := by
    funext p
    exact referenceLatticeGaussianSample_eq_fourier P hP _ p
  rw [hv]

/-- The common compact-shape Gaussian coefficient limits vanish at every
 even order, including order zero. -/
theorem referenceLatticeWardZeroTransferCoefficient_gaussian_area_uniform_odd
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0),
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r)
          atTop (𝓝 (b ω r))) ∧ (∀ ω r, ‖b ω r‖ ≤ C * c ^ r) ∧
          ∀ ω r, Even r → b ω r = 0 := by
  obtain ⟨C, c, hC, hc, hb⟩ :=
    referenceLatticeWardZeroTransferCoefficient_gaussian_area_uniform P hP χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hS hSdet V hV hB
  obtain ⟨b, hlim, hbound⟩ := hb S hS hSdet V hV hB
  refine ⟨b, hlim, hbound, ?_⟩
  intro ω r hr
  exact tendsto_nhds_unique (hlim ω r)
    (referenceLatticeWardZeroTransferCoefficient_even_tendsto_zero P hP χ K hK hdet hvol
      S hS (Real.sqrt V) (Real.sqrt_pos.2 (by linarith)) hB ω r hr)

/-- A geometric series with zero constant coefficient is uniformly linear
in the coupling on its convergence disc. -/
theorem referenceLattice_geometricSeries_norm_tsum_le_linear
    (b : ℕ → ℂ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ r, ‖b r‖ ≤ C * c ^ r) (hzero : b 0 = 0)
    (z : ℂ) (hz : c * ‖z‖ < 1) :
    Summable (fun r => b r * z ^ r) ∧
      ‖∑' r, b r * z ^ r‖ ≤ ‖z‖ * (C * c / (1 - c * ‖z‖)) := by
  have hs := referenceLattice_geometricSeries_norm_tsum_le b C c hC hc hb z hz
  have hb' (r : ℕ) : ‖b (r + 1)‖ ≤ (C * c) * c ^ r := by
    calc
      _ ≤ C * c ^ (r + 1) := hb _
      _ = (C * c) * c ^ r := by rw [pow_succ]; ring
  have ht := referenceLattice_geometricSeries_norm_tsum_le (fun r => b (r + 1))
    (C * c) c (mul_nonneg hC hc) hc hb' z hz
  refine ⟨hs.1, ?_⟩
  have heq : (∑' r, b r * z ^ r) = z * ∑' r, b (r + 1) * z ^ r := by
    rw [hs.1.tsum_eq_zero_add]
    simp only [hzero, zero_mul, zero_add, pow_succ]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    ring
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)

/-- The summed Gaussian zero-transfer coefficient limits are uniformly
linear in the coupling near zero, over all admissible shapes and areas. -/
theorem referenceLatticeWardZeroSeries_gaussian_area_uniform_linear
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0),
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r)
          atTop (𝓝 (b ω r))) ∧ ∀ (ω : Bool) (z : ℂ), c * ‖z‖ < 1 →
        Summable (fun r => b ω r * z ^ r) ∧
          ‖∑' r, b ω r * z ^ r‖ ≤ ‖z‖ * (C * c / (1 - c * ‖z‖)) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    referenceLatticeWardZeroTransferCoefficient_gaussian_area_uniform_odd P hP χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hS hSdet V hV hB
  obtain ⟨b, hlim, hbound, hzero⟩ := h S hS hSdet V hV hB
  refine ⟨b, hlim, ?_⟩
  intro ω z hz
  exact referenceLattice_geometricSeries_norm_tsum_le_linear (b ω) C c hC.le hc.le
    (hbound ω) (hzero ω 0 ⟨0, by simp⟩) z hz

end TiltedIsing.Impl.RG
