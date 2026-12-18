-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellGaussianLimit
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPosition
import Mathlib.Tactic

/-! # Signed finite shell-square readout -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Filter
open scoped Topology

/-- The signed shell-square readout is the integral of the finite double
sum. The order of summation is retained before any absolute value is taken. -/
theorem referenceLatticeGaussianShellSquare_eq_integral_sum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (M : ℤ) (ω : Bool) (N : ℕ) :
    referenceLatticeGaussianShellSquare χ B hB M ω N =
      ∫ x, referenceLatticeQuotientGaussian B x *
        (∑ h ∈ Finset.Icc (M+1) (N : ℤ),
          ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
            referenceLatticeTorusShellPair χ B h j ω ω x)
        ∂referenceLatticePeriodQuotientMeasure B hB := by
  let s := Finset.Icc (M+1) (N : ℤ)
  have hi (h j : ℤ) : Integrable (fun x => referenceLatticeQuotientGaussian B x *
      referenceLatticeTorusShellPair χ B h j ω ω x)
      (referenceLatticePeriodQuotientMeasure B hB) :=
    referenceLatticePeriodQuotientMeasure_complex_integrable_continuous B hB _
      ((referenceLatticeQuotientGaussian_continuous B hB).mul
        (referenceLatticeTorusShellPair_continuous χ B hB h j ω ω))
  unfold referenceLatticeGaussianShellSquare
  change (∑ h ∈ s, ∑ j ∈ s, ∫ x, _ ∂referenceLatticePeriodQuotientMeasure B hB) = _
  simp_rw [← integral_finsetSum s (fun j _ => hi _ j)]
  rw [← integral_finsetSum s (fun h _ => integrable_finsetSum s (fun j _ => hi h j))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Finset.mul_sum]
  rfl

/-- At a representative, the signed double shell sum is the square of the
finite shell kernel. -/
theorem referenceLatticeTorusShellPair_sum_square
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (s : Finset ℤ) (ω : Bool) (x : ℝ × ℝ) :
    (∑ h ∈ s, ∑ j ∈ s,
      referenceLatticeTorusShellPair χ B h j ω ω (QuotientAddGroup.mk x)) =
      (∑ h ∈ s, referenceLatticeTorusShellImageKernel χ B h ω x) ^ 2 := by
  simp only [referenceLatticeTorusShellPair, Quotient.lift_mk, pow_two,
    Finset.sum_mul, Finset.mul_sum, mul_comm]

/-- The finite shell-pair sum equals the square of the difference of the
endpoint covariance bands, with the Fourier displacement convention explicit. -/
theorem referenceLatticeTorusShellPair_range_eq_band_square
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h₀ : ℤ) (n : ℕ)
    (hbound : ∀ i ∈ Finset.range n, h₀ + (i : ℤ) ≤ N)
    (ω : Bool) (x : ℝ × ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      referenceLatticeTorusShellPair χ B (h₀ + (i : ℤ)) (h₀ + (j : ℤ)) ω ω
        (QuotientAddGroup.mk x)) =
    (referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) (h₀ + (n : ℤ) - 1)) ω (-x) -
     referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) (h₀ - 1)) ω (-x)) ^ 2 := by
  simp only [referenceLatticeTorusShellPair, Quotient.lift_mk, pow_two,
    Finset.mul_sum, mul_comm]
  have h := referenceLatticeUVSpatialBand_interval_eq_images χ B hB N h₀ n hbound ω (-x)
  simp only [neg_neg] at h
  rw [← h]
  simp only [Finset.mul_sum, mul_comm]

/-- Reindex an integer shell interval by its distance from its lower endpoint. -/
theorem referenceLattice_shell_interval_sum_range
    {A : Type*} [AddCommMonoid A] (M : ℤ) (N : ℕ) (hM : M < 0) (f : ℤ → A) :
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ), f h) =
      ∑ i ∈ Finset.range (Int.toNat ((N : ℤ) - M)), f (M + 1 + (i : ℤ)) := by
  classical
  apply Finset.sum_bij (fun (h : ℤ) _ => (h - M - 1).toNat)
  · intro h hh
    have hh := Finset.mem_Icc.mp hh
    apply Finset.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    omega
  · intro h hh k hk he
    have hh := Finset.mem_Icc.mp hh
    have hk := Finset.mem_Icc.mp hk
    have he' := congrArg (fun i : ℕ => (i : ℤ)) he
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at he'
    omega
  · intro i hi
    have hi := Finset.mem_range.mp hi
    refine ⟨M + 1 + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have hi' := Int.ofNat_lt.mpr hi
      rw [Int.toNat_of_nonneg (by omega)] at hi'
      omega
    · have : M + 1 + (i : ℤ) - M - 1 = i := by omega
      rw [this, Int.toNat_natCast]
  · intro h hh
    have hh := Finset.mem_Icc.mp hh
    rw [Int.toNat_of_nonneg (by omega)]
    congr 1 <;> omega

/-- The shell interval used in the Gaussian readout reconstructs the finite
cutoff covariance square at each physical representative. -/
theorem referenceLatticeTorusShellPair_interval_eq_band_square
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (M : ℤ) (hM : M < 0)
    (ω : Bool) (x : ℝ × ℝ) :
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        referenceLatticeTorusShellPair χ B h j ω ω (QuotientAddGroup.mk x)) =
    (referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) N) ω (-x) -
     referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) M) ω (-x)) ^ 2 := by
  let n := Int.toNat ((N : ℤ) - M)
  have hn : (n : ℤ) = (N : ℤ) - M := Int.toNat_of_nonneg (by omega)
  have hb : ∀ i ∈ Finset.range n, M + 1 + (i : ℤ) ≤ N := by
    intro i hi
    have hi' := Int.ofNat_lt.mpr (Finset.mem_range.mp hi)
    rw [hn] at hi'
    omega
  rw [referenceLattice_shell_interval_sum_range M N hM]
  simp_rw [referenceLattice_shell_interval_sum_range M N hM]
  change (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, _) = _
  rw [referenceLatticeTorusShellPair_range_eq_band_square χ B hB N (M+1) n hb ω x]
  have he : M + 1 + (n : ℤ) - 1 = (N : ℤ) := by omega
  have he' : M + 1 - 1 = M := by omega
  rw [he, he']

/-- The Gaussian shell readout is the physical cell integral of the square
of the finite cutoff band when the lower cutoff vanishes. -/
theorem referenceLatticeGaussianShellSquare_eq_cutoff_band_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (M : ℤ) (hM : M < 0)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0)
    (ω : Bool) :
    referenceLatticeGaussianShellSquare χ B hB M ω N =
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        (referenceLatticePeriodizedGaussian B x : ℂ) *
          (referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
            (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
              (referenceLatticeModeMomentum B) N) ω (-x)) ^ 2 := by
  let s := Finset.Icc (M + 1) (N : ℤ)
  let f := fun x => referenceLatticeQuotientGaussian B x *
    (∑ h ∈ s, ∑ j ∈ s, referenceLatticeTorusShellPair χ B h j ω ω x)
  have hf : Continuous f := by
    apply (referenceLatticeQuotientGaussian_continuous B hB).mul
    apply continuous_finsetSum
    intro h hh
    apply continuous_finsetSum
    intro j hj
    exact referenceLatticeTorusShellPair_continuous χ B hB h j ω ω
  rw [referenceLatticeGaussianShellSquare_eq_integral_sum]
  change (∫ x, f x ∂referenceLatticePeriodQuotientMeasure B hB) = _
  rw [referenceLatticePeriodQuotientMeasure_complex_integral B hB f (referenceLatticePeriodQuotientMeasure_complex_integrable_continuous B hB f hf).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [f, s]
  rw [referenceLatticeQuotientGaussian_mk,
    referenceLatticeTorusShellPair_interval_eq_band_square χ B hB N M hM ω x]
  have hzero : referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) M) ω (-x) = 0 := by
    simp [referenceLatticeUVSpatialBand, referenceLatticeScalePropagator, hz]
  rw [hzero, sub_zero]

/-- The physical Gaussian readout of the square of the finite cutoff band. -/
@[expose] noncomputable def referenceLatticeGaussianCutoffBandSquare
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) (N : ℕ) : ℂ :=
  ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
    (referenceLatticePeriodizedGaussian B x : ℂ) *
      (referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
        (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
          (referenceLatticeModeMomentum B) N) ω (-x)) ^ 2

/-- The physical cutoff-band square has a finite ultraviolet limit. -/
theorem referenceLatticeGaussianCutoffBandSquare_tendsto
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hBK : B ∈ K) (t : ℝ) (ht : 1 ≤ t)
    (hB : (t • B).det ≠ 0) (M : ℤ) (hM : M < 0)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0)
    (ω : Bool) :
    ∃ z : ℂ, Tendsto (referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω) atTop (𝓝 z) := by
  obtain ⟨z, hzlim⟩ := referenceLatticeGaussianShellSquare_tendsto χ K hK hdet B hBK t ht hB M hM hz ω
  refine ⟨z, ?_⟩
  have heq : referenceLatticeGaussianShellSquare χ (t • B) hB M ω =
      referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω := by
    funext N
    exact referenceLatticeGaussianShellSquare_eq_cutoff_band_integral χ (t • B) hB N M hM hz ω
  rw [← heq]
  exact hzlim

/-- Convergence of the physical cutoff-band square is uniform over the
compact shape family and all dilations at least one. -/
theorem referenceLatticeGaussianCutoffBandSquare_uniform_limit
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ (ω : Bool) (z : ℂ),
      Tendsto (referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω) atTop (𝓝 z) →
      ‖z - referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω H‖ ≤ ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeGaussianShellSquare_uniform_limit χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H hH B hBK t ht hB M hM hz ω z hlim
  have heq : referenceLatticeGaussianShellSquare χ (t • B) hB M ω =
      referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω := by
    funext N
    exact referenceLatticeGaussianShellSquare_eq_cutoff_band_integral χ (t • B) hB N M hM hz ω
  rw [← heq] at hlim ⊢
  exact htail H hH B hBK t ht hB M hM hz ω z hlim

end TiltedIsing.Impl.RG
