-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianShellBound
import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Compact-shape bound for the Gaussian dual moment -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

private theorem gaussian_dilated_term_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (C t : ℝ) (hC : 0 < C) (ht : 0 < t)
    (hc : ∀ p : ℤ × ℤ, momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ≤
      C * momentumNorm (referenceLatticePeriodicMomentum B p)) (p : ℤ × ℤ) :
    momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ^ 2 *
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum (t • B) p)) ^ 2 / 4) ≤
      8 * Real.exp 2 * Real.exp (-Real.sqrt ((C * t)⁻¹ *
        momentumNorm ((p.1 : ℝ), (p.2 : ℝ)))) := by
  have hscale : momentumNorm (referenceLatticePeriodicMomentum (t • B) p) =
      t⁻¹ * momentumNorm (referenceLatticePeriodicMomentum B p) := by
    rw [referenceLatticePeriodicMomentum_dilate B hB t ht]
    change momentumNorm (t⁻¹ * (referenceLatticePeriodicMomentum B p).1,
      t⁻¹ * (referenceLatticePeriodicMomentum B p).2) = _
    exact momentumNorm_scale _ _ (inv_pos.mpr ht)
  have hq : (C * t)⁻¹ * momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ≤
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) := by
    rw [hscale]
    calc
      _ ≤ (C * t)⁻¹ * (C * momentumNorm (referenceLatticePeriodicMomentum B p)) :=
        mul_le_mul_of_nonneg_left (hc p) (by positivity)
      _ = _ := by field_simp
  have he := Real.sqrt_le_sqrt hq
  calc
    _ ≤ 8 * Real.exp 2 * Real.exp (-Real.sqrt
        (momentumNorm (referenceLatticePeriodicMomentum (t • B) p))) :=
      referenceLatticeGaussianSecondMoment_scalar_bound _ (momentumNorm_nonneg _)
    _ ≤ _ := by gcongr

private theorem gaussian_dilated_sum_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (C t D : ℝ) (hC : 0 < C) (ht : 0 < t)
    (hc : ∀ p : ℤ × ℤ, momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ≤
      C * momentumNorm (referenceLatticePeriodicMomentum B p))
    (hsum : Summable (fun p : ℤ × ℤ => Real.exp (-Real.sqrt ((C * t)⁻¹ *
      momentumNorm ((p.1 : ℝ), (p.2 : ℝ))))))
    (hbound : (∑' p : ℤ × ℤ, Real.exp (-Real.sqrt ((C * t)⁻¹ *
      momentumNorm ((p.1 : ℝ), (p.2 : ℝ))))) ≤ D / ((C * t)⁻¹) ^ 2) :
    (∑' p : ℤ × ℤ, momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ^ 2 *
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum (t • B) p)) ^ 2 / 4)) ≤
      8 * Real.exp 2 * (D / ((C * t)⁻¹) ^ 2) := by
  have hinv : (t • B).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') hB
  have hf := referenceLatticeGaussianSample_secondMoment_summable (t • B) hinv
  have hg := hsum.mul_left (8 * Real.exp 2)
  calc
    _ ≤ ∑' p : ℤ × ℤ, 8 * Real.exp 2 * Real.exp (-Real.sqrt ((C * t)⁻¹ *
        momentumNorm ((p.1 : ℝ), (p.2 : ℝ)))) :=
      hf.tsum_le_tsum (gaussian_dilated_term_bound B hB C t hC ht hc) hg
    _ = 8 * Real.exp 2 * (∑' p : ℤ × ℤ, Real.exp (-Real.sqrt ((C * t)⁻¹ *
        momentumNorm ((p.1 : ℝ), (p.2 : ℝ))))) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

/-- The normalized Gaussian dual second moment is bounded uniformly on a
compact family of unit-area shapes and all dilations of size at least one. -/
theorem referenceLatticeGaussianSecondMoment_compact_uniform
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      referenceLatticeGaussianSecondMoment (t • B) ≤ A := by
  have hne : ∀ B ∈ K, B.det ≠ 0 := by
    intro B hB hz
    have := hdet B hB
    simp [hz] at this
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_periodicMomentum_label_bound K hK hne
  obtain ⟨D, hD, hd⟩ := infrared_exp_sqrt_lattice_sum 1 C⁻¹ (by norm_num) (by positivity)
  refine ⟨8 * Real.exp 2 * D * C ^ 2, by positivity, ?_⟩
  intro B hBK t ht
  have ht0 : 0 < t := by linarith
  let r : ℝ := (C * t)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ C⁻¹ := by
    dsimp [r]
    rw [mul_inv_rev]
    nlinarith [inv_le_one_of_one_le₀ ht, inv_pos.mpr hC]
  obtain ⟨hsum, hsumBound⟩ := hd r hr hrle
  have htotal' := gaussian_dilated_sum_bound B (hne B hBK) C t D hC ht0 (hc B hBK)
    (by simpa [r] using hsum) (by simpa [r] using hsumBound)
  have hdet' : |(t • B).det|⁻¹ = (t ^ 2)⁻¹ := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos ht0 _), hdet B hBK, mul_one]
  unfold referenceLatticeGaussianSecondMoment
  rw [hdet']
  calc
    _ ≤ (t ^ 2)⁻¹ * (8 * Real.exp 2 * (D / r ^ 2)) :=
      mul_le_mul_of_nonneg_left htotal' (by positivity)
    _ = _ := by dsimp [r]; field_simp

/-- The centered periodized Gaussian shell-pair bound is uniform over
compact unit-area shape families and all dilations at least one. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_compact_uniform
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        referenceLatticeCenteredGaussianWeight (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
            (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  have hne : ∀ B ∈ K, B.det ≠ 0 := by
    intro B hB hz
    have := hdet B hB
    simp [hz] at this
  obtain ⟨A, hA, ha⟩ := referenceLatticeGaussianSecondMoment_compact_uniform K hK hdet
  obtain ⟨C, hC, hc⟩ := referenceLatticeTorusShellPair_centeredGaussian_bound χ K hK hne
  refine ⟨A * C, by positivity, ?_⟩
  intro B hBK t ht hB N h j hj ω ν
  calc
    _ ≤ ENNReal.ofReal (referenceLatticeGaussianSecondMoment (t • B)) *
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) :=
      hc B hBK t (by linarith) hB N h j hj ω ν
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
      gcongr
      exact ha B hBK t ht
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA.le]
      congr 1
      ring

end TiltedIsing.Impl.RG
