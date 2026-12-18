-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.JetKernelLowFourierSupport
import TiltedIsing.Impl.RG.JetKernelMomentumRepresentative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A summable source profile with a nonzero Fourier coefficient on the band -/

public section

namespace TiltedIsing.Impl.RG

open Set Metric
open scoped ContDiff

/-- A smooth density supported in the central momentum ball yields an
absolutely summable profile. Its Fourier coefficients are nonzero on
the whole open ball, including both signs of a tested momentum. -/
theorem exists_routeBBandProfile_fourier_ne_zero {r : ℝ} (hr : r ≤ Real.pi) :
    ∃ A : (ℤ × ℤ) → ℂ, RouteBBandProfile r A ∧
      ∀ θ : ℝ × ℝ, ‖θ‖ < r →
        (∑' z, A z * renormalizedLatticeCharacter θ (selectedPatchFourierCoord z)) ≠ 0 := by
  obtain ⟨b, hb, hSmooth, _⟩ := (isOpen_ball (x := (0 : ℝ × ℝ)) (ε := r)).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  let f (q : ℝ × ℝ) : ℂ := (b q : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hSmooth
  have hOutside (q : ℝ × ℝ) (hq : r ≤ ‖q‖) : f q = 0 := by
    have h : q ∉ Function.support b := by
      rw [hb, mem_ball, dist_zero_right]
      exact not_lt_of_ge hq
    exact Complex.ofReal_eq_zero.mpr (by simpa only [Function.mem_support, not_not] using h)
  have hSeam (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart f x = 0 := by
    apply hOutside
    apply hr.trans
    change Real.pi ≤ ‖(2 * Real.pi * x 0, 2 * Real.pi * x 1)‖
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨i, hi⟩ := hx
    have hBound : Real.pi ≤ |2 * Real.pi * x i| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith only [mul_le_mul_of_nonneg_left hi Real.two_pi_pos.le]
    fin_cases i
    · exact hBound.trans (le_max_left _ _)
    · exact hBound.trans (le_max_right _ _)
  let K (z : ℤ × ℤ) := shellInverseFourierInterpolation f (rgIntegerDisplacement z)
  let E : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  let A (z : ℤ × ℤ) := K (E z)
  have hSum (θ : ℝ × ℝ) :
      (∑' z, A z * renormalizedLatticeCharacter θ (selectedPatchFourierCoord z)) =
        jetLatticeFourier K (-θ) := by
    unfold jetLatticeFourier
    rw [← E.tsum_eq]
    simp only [neg_neg]
    apply tsum_congr
    intro z
    have hCoord : selectedPatchFourierCoord (E z) = z := by
      ext <;> simp [E, selectedPatchFourierCoord]
    simp only [A, hCoord, show E (E z) = z from hCoord]
  refine ⟨A, ⟨(jetSmoothKernel_lattice_summable f hf hSeam).comp_injective E.injective, ?_⟩, ?_⟩
  · intro θ hθ
    obtain ⟨q, hq, hRec, hFourier⟩ := jetMomentum_centralRepresentative (-θ)
    rw [hSum, hFourier K, jetSmoothKernel_latticeFourier f hf hSeam q hq]
    have ht := hθ (-(-θ - q)) (jetReciprocalMomentum_neg hRec)
    have he : θ - -(-θ - q) = -q := by abel
    rw [he, norm_neg] at ht
    exact hOutside q ht.le
  · intro θ hθ
    rw [hSum, jetSmoothKernel_latticeFourier f hf hSeam (-θ)
      (by simpa only [norm_neg] using hθ.le.trans hr)]
    have h : -θ ∈ Function.support b := by
      rw [hb, mem_ball, dist_zero_right, norm_neg]
      exact hθ
    exact Complex.ofReal_ne_zero.mpr h

end TiltedIsing.Impl.RG
