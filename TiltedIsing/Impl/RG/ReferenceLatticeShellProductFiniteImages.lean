-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductDecay

@[expose] public section

open MeasureTheory
open scoped FourierTransform

namespace TiltedIsing.Impl.RG

/-- The retained mixed-shell trace is its physical-image sum. -/
theorem referenceLattice_shellProduct_finite_images
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h j : ℤ) (hh : h ≤ N) (chirality : Bool) :
    (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k) =
    (referenceLatticeVolume B : ℂ) * ∑' n : ℤ × ℤ,
      referenceDensityTorusImageSign n * shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
          referenceLatticeShellProfilePropagator χ j chirality q)
        (referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ))) := by
  classical
  have hd : ((B⁻¹).transpose).det ≠ 0 := by
    simp [Matrix.det_transpose, Matrix.det_nonsing_inv, hB]
  have hp := referenceLattice_shellProduct_shifted_poisson_images χ 1 (by norm_num) h j
    chirality (B⁻¹).transpose hd (fun _ => 1 / 2)
  have hinv : (((B⁻¹).transpose)⁻¹).transpose = B := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
  have hdet : |((B⁻¹).transpose).det⁻¹| = referenceLatticeVolume B := by
    simp [Matrix.det_transpose, Matrix.det_nonsing_inv, referenceLatticeVolume, hB]
  rw [hinv, hdet] at hp
  simp only [div_one, one_smul, one_pow, mul_one] at hp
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
  rw [hl'] at hp
  rw [hp, ← tsum_mul_left]
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm
  rw [← e.tsum_eq]
  let en : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  rw [← en.tsum_eq]
  apply tsum_congr
  intro n
  have hn : en n = -n := by ext <;> simp [en]
  simp only [hn, e, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, referenceLattice_half_period_character,
    referenceDensityTorusImageSign_neg]
  have harg : -(referenceLatticeMatrixApply B (((-n).1 : ℝ), ((-n).2 : ℝ))) =
      referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)) := by
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  rw [harg]
  have hs : referenceDensityTorusImageSign ((-n).1, (-n).2) =
      referenceDensityTorusImageSign n := by
    cases n with
    | mk n₁ n₂ => exact referenceDensityTorusImageSign_neg (n₁, n₂)
  rw [hs]
  norm_num
  ring

/-- The continuum contribution vanishes, so the retained trace is a sum
of nonzero physical images. -/
theorem referenceLattice_shellProduct_finite_images_nonzero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h j : ℤ) (hh : h ≤ N) (chirality : Bool) :
    (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality k) =
    (referenceLatticeVolume B : ℂ) * ∑' n : {n : ℤ × ℤ // n ≠ 0},
      referenceDensityTorusImageSign n.1 * shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
          referenceLatticeShellProfilePropagator χ j chirality q)
        (referenceLatticeMatrixApply B ((n.1.1 : ℝ), (n.1.2 : ℝ))) := by
  rw [referenceLattice_shellProduct_finite_images χ B hB N h j hh chirality]
  congr 1
  symm
  apply tsum_subtype_eq_of_support_subset
    (s := {n : ℤ × ℤ | n ≠ 0})
    (f := fun n => referenceDensityTorusImageSign n * shellInverseFourierInterpolation
      (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
        referenceLatticeShellProfilePropagator χ j chirality q)
      (referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ))))
  intro n hn
  by_contra hne
  have hn0 : n = 0 := by simpa using hne
  apply hn
  have hz : shellInverseFourierInterpolation
      (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
        referenceLatticeShellProfilePropagator χ j chirality q) 0 = 0 := by
    unfold shellInverseFourierInterpolation
    simp only [momentumPairing, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [← Measure.volume_eq_prod, referenceLattice_shellProduct_continuum_integral_eq_zero]
    simp
  have hz' : shellInverseFourierInterpolation
      (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
        referenceLatticeShellProfilePropagator χ j chirality q) (0, 0) = 0 := by
    convert hz
  simp [hn0, referenceLatticeMatrixApply, hz']

/-- The volume-normalized retained mixed-shell trace obeys the uniform
nonzero-image decay estimate. -/
theorem referenceLattice_shellProduct_compact_trace_bound
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) {k : ℕ} (hk : 2 < k)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hBt : (t • B).det ≠ 0) (N : ℕ) (h j : ℤ), h ≤ N → j - h ∈ J →
      ∀ chirality : Bool,
      ‖(∑ p ∈ (referenceLatticeRetainedModeSet_finite χ (t • B) hBt N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) h chirality p *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) j chirality p) /
          (referenceLatticeVolume (t • B) : ℂ)‖ ≤
      (C / ((2 : ℝ) ^ h * (t * a)) ^ k) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          (momentumNorm ((n.1.1 : ℝ), (n.1.2 : ℝ)))⁻¹ ^ k := by
  obtain ⟨a, C, ha, hC, hsum⟩ :=
    referenceLattice_shellProduct_compact_image_sum_bound χ J hk K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht hBt N h j hh hj chirality
  obtain ⟨hf, hb⟩ := hsum B hB t ht h j hj chirality
  have hs (n : ℤ × ℤ) : ‖referenceDensityTorusImageSign n‖ = 1 := by
    by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
  have hnorm : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} =>
      ‖referenceDensityTorusImageSign n.1 * shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ h chirality q *
          referenceLatticeShellProfilePropagator χ j chirality q)
        (referenceLatticeMatrixApply (t • B) ((n.1.1 : ℝ), (n.1.2 : ℝ)))‖) := by
    simpa only [norm_mul, hs, one_mul] using hf
  have hv : (referenceLatticeVolume (t • B) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos (t • B) hBt).ne'
  rw [referenceLattice_shellProduct_finite_images_nonzero χ (t • B) hBt N h j hh chirality,
    mul_div_cancel_left₀ _ hv]
  have hn := norm_tsum_le_tsum_norm hnorm
  simp only [norm_mul, hs, one_mul] at hn
  exact hn.trans hb

end TiltedIsing.Impl.RG
