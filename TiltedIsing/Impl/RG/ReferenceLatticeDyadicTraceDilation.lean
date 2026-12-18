-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicTraceReduction
public import TiltedIsing.Impl.RG.ReferenceLatticeShellRadialIntegral

/-! # Dyadic dilation of cutoff traces -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- Dilating a lattice by a dyadic factor shifts the ultraviolet cutoff index. -/
theorem referenceLatticeCutoffMultiplier_dyadic_dilate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (m N : ℕ) (k : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ ((2 : ℝ) ^ m • B) N k =
      referenceLatticeCutoffMultiplier χ B (N + m) k := by
  unfold referenceLatticeCutoffMultiplier
  rw [referenceLatticeModeMomentum_dilate B hB ((2 : ℝ) ^ m) (by positivity) k,
    smul_smul]
  congr 2
  simp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale, pow_add, mul_inv_rev, mul_comm]

/-- At corresponding cutoffs a dyadically dilated raw propagator scales linearly. -/
theorem referenceLatticeRawPropagatorMultiplier_dyadic_dilate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (m N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeRawPropagatorMultiplier χ ((2 : ℝ) ^ m • B) N ω k =
      ((2 : ℂ) ^ m) * referenceLatticeRawPropagatorMultiplier χ B (N + m) ω k := by
  have h := referenceLatticeUncutMultiplier_dilate B hB ((2 : ℝ) ^ m) (by positivity) ω k
  simp only [referenceLatticeUncutMultiplier] at h
  rw [referenceLatticeRawPropagatorMultiplier, referenceLatticeRawPropagatorMultiplier,
    referenceLatticeCutoffMultiplier_dyadic_dilate χ B hB m N k]
  rw [div_eq_mul_inv, div_eq_mul_inv, h]
  push_cast
  ring

/-- Every positive power trace at a dyadically dilated lattice equals the
corresponding shifted trace times the appropriate power of the dilation. -/
theorem referenceLattice_raw_trace_dyadic_dilate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (m N : ℕ) (hD : (((2 : ℝ) ^ m) • B).det ≠ 0)
    (ω : Bool) (r : ℕ) (hr : r ≠ 0) :
    (∑ k : ReferenceLatticeRetainedMode χ ((2 : ℝ) ^ m • B) hD N,
      referenceLatticeRawPropagatorMultiplier χ ((2 : ℝ) ^ m • B) N ω k.1 ^ r) =
    ((2 : ℂ) ^ m) ^ r * ∑ k : ReferenceLatticeRetainedMode χ B hB (N + m),
      referenceLatticeRawPropagatorMultiplier χ B (N + m) ω k.1 ^ r := by
  have hleft := referenceLatticeRetainedMode_sum_eq_tsum χ _ hD N
    (fun k => referenceLatticeRawPropagatorMultiplier χ ((2 : ℝ) ^ m • B) N ω k ^ r) (by
      intro k hk
      simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ _ N ω hk, hr])
  have hright := referenceLatticeRetainedMode_sum_eq_tsum χ B hB (N + m)
    (fun k => referenceLatticeRawPropagatorMultiplier χ B (N + m) ω k ^ r) (by
      intro k hk
      simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ B (N + m) ω hk, hr])
  rw [hleft, hright]
  simp_rw [referenceLatticeRawPropagatorMultiplier_dyadic_dilate χ B hB m N ω, mul_pow]
  exact tsum_mul_left

/-- Quadratic cutoff trace limits scale under every positive dyadic dilation. -/
theorem referenceLattice_quadratic_trace_tendsto_dyadic_dilate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (m : ℕ) (hD : (((2 : ℝ) ^ m) • B).det ≠ 0)
    (ω : Bool) (c : ℂ)
    (hc : Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ ((2 : ℝ) ^ m • B) hD N,
      referenceLatticeRawPropagatorMultiplier χ ((2 : ℝ) ^ m • B) N ω k.1 ^ 2)
      atTop (𝓝 (((2 : ℂ) ^ m) ^ 2 * c)) := by
  have h := (hc.comp (tendsto_add_atTop_nat m)).const_mul (((2 : ℂ) ^ m) ^ 2)
  exact h.congr' (Filter.Eventually.of_forall fun N =>
    (referenceLattice_raw_trace_dyadic_dilate χ B hB m N hD ω 2 (by decide)).symm)

/-- Constant-source determinant coefficients scale with their degree under
positive dyadic lattice dilations. -/
theorem referenceLattice_chiral_tendsto_dyadic_dilate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (m : ℕ) (hD : (((2 : ℝ) ^ m) • B).det ≠ 0)
    (ω : Bool) (n : ℕ) (A : ℂ)
    (hA : Tendsto (fun N : ℕ =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n)
      atTop (𝓝 A)) :
    Tendsto (fun N : ℕ =>
      (referenceLatticeConstantSourcePolynomial
        (referenceLatticeDatum χ ((2 : ℝ) ^ m • B) hD N) ω).coeff n)
      atTop (𝓝 (((2 : ℂ) ^ m) ^ n * A)) := by
  obtain ⟨c, hc⟩ := referenceLattice_quadratic_trace_tendsto χ B hB ω
  have hd := referenceLattice_quadratic_trace_tendsto_dyadic_dilate χ B hB m hD ω c hc
  have h := referenceLattice_chiral_dilation_of_quadratic_trace χ B hB
    ((2 : ℝ) ^ m) (by positivity) hD ω c hc (by simpa using hd) n A hA
  simpa using h

/-- The continuum quadratic trace of the difference between two dilated
radial cutoffs vanishes. This is the angular cancellation needed in the
annular comparison for an arbitrary positive dilation. -/
theorem referenceLattice_dilated_cutoff_difference_integral
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool) :
    (∫ q : ℝ × ℝ, (((χ.chi (a⁻¹ • q)) ^ 2 - (χ.chi q) ^ 2 : ℝ) : ℂ) *
      (referenceDensityShellDispersion ω q ^ 2)⁻¹) = 0 := by
  have hn (q : ℝ × ℝ) : 0 ≤ momentumNorm q := by
    exact Real.sqrt_nonneg _
  have haxis (r : ℝ) (hr : 0 ≤ r) : momentumNorm (r, 0) = r := by
    simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  have hrad (q : ℝ × ℝ) : χ.chi (a⁻¹ • q) =
      χ.chi (a⁻¹ * momentumNorm q, 0) := by
    apply χ.chi_radial
    change momentumNorm (a⁻¹ * q.1, a⁻¹ * q.2) = _
    rw [momentumNorm_scale q a⁻¹ (inv_pos.mpr ha), haxis _ (mul_nonneg (le_of_lt (inv_pos.mpr ha)) (hn q))]
  have hrad' (q : ℝ × ℝ) : χ.chi q = χ.chi (momentumNorm q, 0) := by
    apply χ.chi_radial
    rw [haxis _ (hn q)]
  have heq : (fun q : ℝ × ℝ =>
      (((χ.chi (a⁻¹ • q)) ^ 2 - (χ.chi q) ^ 2 : ℝ) : ℂ) *
        (referenceDensityShellDispersion ω q ^ 2)⁻¹) =
      fun q => (((χ.chi (a⁻¹ * momentumNorm q, 0)) ^ 2 -
        (χ.chi (momentumNorm q, 0)) ^ 2 : ℝ) : ℂ) *
        (referenceDensityShellDispersion ω q ^ 2)⁻¹ := by
    funext q
    rw [hrad q, hrad' q]
  rw [heq]
  exact referenceLattice_radial_inv_shellDispersion_sq_integral ω
    (fun r => (((χ.chi (a⁻¹ * r, 0)) ^ 2 - (χ.chi (r, 0)) ^ 2 : ℝ) : ℂ))

end TiltedIsing.Impl.RG
