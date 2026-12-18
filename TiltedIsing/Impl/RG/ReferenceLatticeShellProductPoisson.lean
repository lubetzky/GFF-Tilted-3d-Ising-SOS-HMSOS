-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson

@[expose] public section

open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

namespace TiltedIsing.Impl.RG

/-- The mixed shell product sampled on an invertible lattice has compactly supported
Schwartz regularity. -/
theorem referenceLattice_shellProduct_profileSchwartz_matrix
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h j : ℤ)
    (chirality : Bool) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
        referenceLatticeShellProfilePropagator χ j chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  obtain ⟨g, R, hg, hz⟩ := referenceLattice_shell_profileSchwartz_matrix χ L hL h chirality 0 B hB
  obtain ⟨k, _, hk, _⟩ := referenceLattice_shell_profileSchwartz_matrix χ L hL j chirality 0 B hB
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) :
        IsCompact ((WithLp.toLp 2) '' Set.Icc (fun _ : Fin 2 => -R) (fun _ => R)))
    intro q hq
    refine ⟨q.ofLp, ?_, rfl⟩
    constructor <;> intro i
    · by_contra hh
      have hlt : q.ofLp i < -R := lt_of_not_ge hh
      exact hq (hz _ ⟨i, (by linarith : R < -q.ofLp i).trans_le (neg_le_abs _)⟩)
    · by_contra hh
      exact hq (hz _ ⟨i, (lt_of_not_ge hh).trans_le (le_abs_self _)⟩)
  have hc' : HasCompactSupport (fun q => g q * k q) := hc.mul_right
  let f : 𝓢(ReferenceSamplingPlane, ℂ) := hc'.toSchwartzMap
    ((g.smooth (⊤ : ℕ∞)).mul (k.smooth (⊤ : ℕ∞)))
  refine ⟨f, R, ?_, ?_⟩
  · intro q
    change g (WithLp.toLp 2 q) * k (WithLp.toLp 2 q) = _
    rw [hg, hk]
    simp [momentumPairing]
  · intro q hq
    change g (WithLp.toLp 2 q) * k (WithLp.toLp 2 q) = 0
    rw [hz q hq, zero_mul]

/-- Shifted Poisson summation for a mixed shell product on any invertible lattice. -/
theorem referenceLattice_shellProduct_shifted_poisson_matrix
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h j : ℤ)
    (chirality : Bool) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : Fin 2 → ℝ) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
        referenceLatticeShellProfilePropagator χ j chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1))) ∧
      (∑' z : ℤ × ℤ,
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) *
        referenceLatticeShellProfilePropagator χ j chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2))) =
        ∑' n : Fin 2 → ℤ, 𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  obtain ⟨f, R, hf, hz⟩ := referenceLattice_shellProduct_profileSchwartz_matrix χ L hL h j chirality B hB
  refine ⟨f, hf, ?_⟩
  have hp := referenceUV_shifted_poisson f R hz a
  simpa only [hf, Pi.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] using hp

/-- The zero Fourier coefficient in mixed-shell Poisson summation vanishes. -/
theorem referenceLattice_shellProduct_sampled_fourier_zero
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h j : ℤ)
    (chirality : Bool) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hf : ∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
      referenceLatticeShellProfilePropagator χ h chirality
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
      referenceLatticeShellProfilePropagator χ j chirality
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1))) :
    𝓕 f (referenceLatticePoint 0) = 0 := by
  let m : (ℝ × ℝ) → ℂ := fun q => referenceLatticeShellProfilePropagator χ h chirality q *
    referenceLatticeShellProfilePropagator χ j chirality q
  have hf' : ∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
      m ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) 0 : ℝ)) := by
    intro q
    simpa [m, momentumPairing] using hf q
  rw [referenceLattice_sampled_fourier_apply m L hL 0 B hB f hf' 0]
  have hz : shellInverseFourierInterpolation m 0 = 0 := by
    unfold shellInverseFourierInterpolation
    simp only [momentumPairing, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [← Measure.volume_eq_prod, referenceLattice_shellProduct_continuum_integral_eq_zero]
    simp
  have hy : -(0 + L • referenceLatticeMatrixApply (B⁻¹).transpose
      ((0 : ℝ), (0 : ℝ))) = (0 : ℝ × ℝ) := by
    simp [referenceLatticeMatrixApply]
  simp only [Pi.zero_apply, Int.cast_zero, hy, hz, mul_zero]

/-- The finite mixed-shell trace equals its Poisson sum, whose zero Fourier mode vanishes. -/
theorem referenceLattice_shellProduct_finite_poisson
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h j : ℤ) (hh : h ≤ N) (chirality : Bool) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ),
      𝓕 f (referenceLatticePoint 0) = 0 ∧
      (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k) =
      ∑' n : Fin 2 → ℤ, 𝓕 f (referenceLatticePoint n) *
        UnitAddTorus.mFourier n (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) := by
  classical
  have hd : ((B⁻¹).transpose).det ≠ 0 := by
    simp [Matrix.det_transpose, Matrix.det_nonsing_inv, hB]
  obtain ⟨f, hf, hp⟩ := referenceLattice_shellProduct_shifted_poisson_matrix χ 1 (by norm_num)
    h j chirality (B⁻¹).transpose hd (fun _ => 1 / 2)
  refine ⟨f, referenceLattice_shellProduct_sampled_fourier_zero χ 1 (by norm_num)
    h j chirality (B⁻¹).transpose hd f hf, ?_⟩
  have hl : (∑' k : ℤ × ℤ,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k) =
      ∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k := by
    apply tsum_eq_sum
    intro k hk
    rw [referenceLatticeShellPropagator_zero_off_retained χ B N h hh chirality k (by simpa using hk), zero_mul]
  have hl' : (∑' k : ℤ × ℤ,
      referenceLatticeShellProfilePropagator χ h chirality
        ((2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose
          ((1 / 2 : ℝ) + k.1, (1 / 2 : ℝ) + k.2)) *
      referenceLatticeShellProfilePropagator χ j chirality
        ((2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose
          ((1 / 2 : ℝ) + k.1, (1 / 2 : ℝ) + k.2))) =
      ∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k := by
    convert hl using 1 <;> congr 2 <;> funext k <;>
      simp [referenceLatticeModeMomentum, referenceDensityModeCoordinate, add_comm,
        referenceLatticeShellProfilePropagator, referenceLatticeShellPropagator,
        referenceLatticeShellProfileCutoff, referenceLatticeShellCutoff, referenceLatticeScaleCutoff]
  simp only [div_one, one_smul] at hp
  exact hl'.symm.trans hp

end TiltedIsing.Impl.RG
