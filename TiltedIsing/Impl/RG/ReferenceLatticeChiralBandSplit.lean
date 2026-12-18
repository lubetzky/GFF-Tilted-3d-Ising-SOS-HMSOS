-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralDeterminant
import TiltedIsing.Impl.RG.ReferenceLatticeShellTelescope
import Mathlib.Tactic

/-! # The localized low and high parts of the chiral determinant -/

@[expose] public section

open scoped BigOperators
open Classical

namespace TiltedIsing.Impl.RG

/-- The orthonormal Fourier matrix of a cumulative propagator followed by
multiplication, compressed to the modes retained at the ultraviolet cutoff. -/
noncomputable def referenceLatticeChiralScaleMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M : ℤ)
    (a : (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
  fun i j =>
    let k := (referenceLatticeModeEnumeration χ B hB N i).1
    let l := (referenceLatticeModeEnumeration χ B hB N j).1
    referenceLatticeTorusScalePropagator χ B M ω k * a (k - l)

/-- In physical Fourier coordinates the covariance volume and the density
normalization cancel against the conversion to integral source coefficients. -/
theorem referenceLatticeChiralSourceMatrix_eq_scaleMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ) :
    referenceLatticeChiralSourceMatrix χ B hB N ω A =
      referenceLatticeChiralScaleMatrix χ B hB N ω N A := by
  ext i j
  let v := (referenceLatticeVolume B : ℂ)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  let e := referenceLatticeModeEnumeration χ B hB N
  let P : Matrix (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) ℂ :=
    fun i j => (v ^ 2)⁻¹ * (v * A ((e i).1 - (e j).1))
  change (Matrix.diagonal (fun i => v * referenceLatticePropagatorMultiplier χ B hB N ω (e i)) *
    P) i j = _
  rw [Matrix.diagonal_mul]
  have hg : referenceLatticePropagatorMultiplier χ B hB N ω (e i) =
      referenceLatticeTorusScalePropagator χ B N ω (e i).1 := by
    simp only [referenceLatticeScalePropagator, referenceLatticeScaleCutoff,
      referenceLatticePropagatorMultiplier, referenceLatticeCutoffMultiplier,
      referenceDensityPhysicalCutoffScale, referenceDensityUVScale,
      referenceDensityShellDispersion, referenceLatticeTorusMomentum, zpow_neg, zpow_natCast]
  change (v * referenceLatticePropagatorMultiplier χ B hB N ω (e i)) *
      ((v ^ 2)⁻¹ * (v * A ((e i).1 - (e j).1))) =
    referenceLatticeTorusScalePropagator χ B N ω (e i).1 * A ((e i).1 - (e j).1)
  rw [hg]
  field_simp [hv]

private theorem mixedCutoffPropagator_eq_sub_scale
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (M : ℤ) (hMN : M ≤ N) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeMixedCutoffPropagator χ B M N ω k =
      referenceLatticeTorusScalePropagator χ B N ω k -
        referenceLatticeTorusScalePropagator χ B M ω k := by
  let n := ((N : ℤ) - M).toNat
  have hN : M + (n : ℤ) = N := by dsimp [n]; omega
  unfold referenceLatticeMixedCutoffPropagator
  rw [show (∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
      referenceLatticeTorusShellPropagator χ B h ω k) =
      ∑ i ∈ Finset.range n, referenceLatticeTorusShellPropagator χ B (M + 1 + (i : ℤ)) ω k by
    refine Finset.sum_bij' (fun h _ => (h - (M + 1)).toNat)
      (fun i _ => M + 1 + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      simp only [Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      omega
    · intro i hi
      omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      congr 1
      omega]
  rw [referenceLatticeShellPropagator_sum_eq_sub_scalePropagator]
  rw [show M + 1 + (n : ℤ) - 1 = N by omega, show M + 1 - 1 = M by omega]

/-- The high band is the difference of the cumulative matrices at its endpoints. -/
theorem referenceLatticeChiralBandMatrix_eq_sub_scaleMatrix
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M : ℤ) (hMN : M ≤ N)
    (a : (ℤ × ℤ) → ℂ) :
    referenceLatticeChiralBandMatrix χ B hB N ω M a =
      referenceLatticeChiralScaleMatrix χ B hB N ω N a -
        referenceLatticeChiralScaleMatrix χ B hB N ω M a := by
  ext i j
  simp only [referenceLatticeChiralBandMatrix, referenceLatticeChiralScaleMatrix,
    Matrix.sub_apply, mixedCutoffPropagator_eq_sub_scale χ B N M hMN, sub_mul]

/-- A source decomposition on the retained transfer set gives the split. The low part consists of the whole scale-zero
term and each box's intermediate band, with its own upper endpoint. -/
theorem referenceLatticeChiralSourceMatrix_sub_high_eq_low_add_intermediate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (A : (ℤ × ℤ) →₀ ℂ) (n : ℕ)
    (M : Fin n → ℤ) (a : Fin n → (ℤ × ℤ) → ℂ)
    (hM : ∀ q, M q ≤ N)
    (ha : ∀ p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N),
      A p = ∑ q, a q p) :
    referenceLatticeChiralSourceMatrix χ B hB N ω A -
      (∑ q, referenceLatticeChiralBandMatrix χ B hB N ω (M q) (a q)) =
      referenceLatticeChiralScaleMatrix χ B hB N ω 0 A +
        ∑ q, (referenceLatticeChiralScaleMatrix χ B hB N ω (M q) (a q) -
          referenceLatticeChiralScaleMatrix χ B hB N ω 0 (a q)) := by
  rw [referenceLatticeChiralSourceMatrix_eq_scaleMatrix]
  simp_rw [fun q => referenceLatticeChiralBandMatrix_eq_sub_scaleMatrix χ B hB N ω
    (M q) (hM q) (a q)]
  ext i j
  let e := referenceLatticeModeEnumeration χ B hB N
  let p := (e i).1 - (e j).1
  have hp : p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N) :=
    Finset.mem_image.mpr ⟨(e i, e j), Finset.mem_univ _, rfl⟩
  let g := fun m => referenceLatticeTorusScalePropagator χ B m ω (e i).1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    referenceLatticeChiralScaleMatrix]
  change g N * A p - (∑ q, (g N * a q p - g (M q) * a q p)) =
      g 0 * A p + ∑ q, (g (M q) * a q p - g 0 * a q p)
  rw [ha p hp]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  abel

end TiltedIsing.Impl.RG
