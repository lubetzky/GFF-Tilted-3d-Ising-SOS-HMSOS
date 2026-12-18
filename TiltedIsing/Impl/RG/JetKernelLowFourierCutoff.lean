-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowFourierSupport
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

/-!
# Exact closed-ball support of the first lattice Fourier series

 A cutoff with an arbitrarily narrow collar around
the low ball reproduces a low function exactly. Fourier transforming
that absolutely summable convolution proves exclusion outside the
closed ball, without a spectral-density regularity premise.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Product coordinates identify the Euclidean momentum norm with
the complex-plane norm used by the low-function carrier. -/
theorem jetComplexCoordinates_norm (q : ℝ × ℝ) :
    ‖(⟨q.1, q.2⟩ : ℂ)‖ = momentumNorm q := by
  simp [Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]

/-- Signed low momenta have the same Euclidean radius. -/
theorem jetSignedCoordinates_euclidean_norm (α : Fin 4) (q : ℂ) :
    momentumNorm (jetSignedCoordinates α q) = ‖q‖ := by
  rw [← jetComplexCoordinates_norm]
  have he : (⟨(jetSignedCoordinates α q).1, (jetSignedCoordinates α q).2⟩ : ℂ) =
      jetLabelSign α • q := by
    apply Complex.ext <;> simp [jetSignedCoordinates]
  rw [he, norm_smul, Real.norm_eq_abs]
  have hs : |jetLabelSign α| = 1 := by
    unfold jetLabelSign
    split_ifs <;> norm_num
  rw [hs, one_mul]

/-- Smooth central-chart cutoffs exist with any positive collar
strictly inside the momentum chart, not just a fixed dilation ratio. -/
theorem jetLow_smoothCutoff (R u : ℝ) (hR : 0 < R) (hRu : R < u) (hu : u < Real.pi) :
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0) ∧
      (∀ q : ℝ × ℝ, momentumNorm q ≤ R → f q = 1) ∧
      (∀ q : ℝ × ℝ, u ≤ momentumNorm q → f q = 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨R, u, hR, hRu⟩
  let f := fun q : ℝ × ℝ => (b (⟨q.1, q.2⟩ : ℂ) : ℂ)
  have hcoord : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) := by
    have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    convert hc using 1
    funext q
    apply Complex.ext <;> simp
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp hcoord)
  have hzero (q : ℝ × ℝ) (hq : u ≤ momentumNorm q) : f q = 0 := by
    have hb : b (⟨q.1, q.2⟩ : ℂ) = 0 := b.zero_of_le_dist
      (by simpa only [dist_zero_right, jetComplexCoordinates_norm] using hq)
    simp only [f, hb, Complex.ofReal_zero]
  refine ⟨f, hf, ?_, ?_, hzero⟩
  · intro x hx
    apply hzero
    obtain ⟨i, hi⟩ := hx
    have hn : Real.pi ≤ ‖(⟨2 * Real.pi * x 0, 2 * Real.pi * x 1⟩ : ℂ)‖ := by
      fin_cases i
      · change (1 / 2 : ℝ) ≤ |x 0| at hi
        have hh := Complex.abs_re_le_norm (⟨2 * Real.pi * x 0, 2 * Real.pi * x 1⟩ : ℂ)
        change |2 * Real.pi * x 0| ≤ _ at hh
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hh
        nlinarith [Real.pi_pos]
      · change (1 / 2 : ℝ) ≤ |x 1| at hi
        have hh := Complex.abs_im_le_norm (⟨2 * Real.pi * x 0, 2 * Real.pi * x 1⟩ : ℂ)
        change |2 * Real.pi * x 1| ≤ _ at hh
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hh
        nlinarith [Real.pi_pos]
    exact hu.le.trans (hn.trans_eq
      (jetComplexCoordinates_norm (2 * Real.pi * x 0, 2 * Real.pi * x 1)))
  · intro q hq
    have hb : b (⟨q.1, q.2⟩ : ℂ) = 1 := b.one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall, dist_zero_right, jetComplexCoordinates_norm] using hq)
    simp only [f, hb, Complex.ofReal_one]

/-- A smooth multiplier equal to one on the spectral measure
reproduces the continuous lattice Fourier series of a summable low
function, even when its spectrum is singular. -/
theorem JetLowFunction.smoothFilter_mul_latticeFourier_eq_self
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (hR : R ≤ Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hone : ∀ᵐ q ∂φ.spectralMeasure, f (jetSignedCoordinates α q) = 1)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    f q * jetLatticeFourier φ.latticeValue q = jetLatticeFourier φ.latticeValue q := by
  let B := fun x : ℤ × ℤ => shellInverseFourierInterpolation f (rgIntegerDisplacement x)
  have he (a : ℤ × ℤ) : (∑' y : ℤ × ℤ, B (a - y) * φ.latticeValue y) = φ.latticeValue a := by
    have hh := ((finTwoArrowEquiv ℤ).hasSum_iff
      (f := fun y : ℤ × ℤ => shellInverseFourierInterpolation f
        (((a.1 : ℝ), (a.2 : ℝ)) - rgIntegerDisplacement y) * φ.latticeValue y)).mp
      (φ.smoothFilter_hasSum hR f hf hz (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ))
    have hv : (∫ q, f (jetSignedCoordinates α q) *
        Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ q
          (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) : ℝ) : ℂ)) * φ.density q ∂φ.spectralMeasure) =
        φ.latticeValue a := by
      rw [latticeValue, φ.value_eq_integral_phase]
      apply integral_congr_ae
      filter_upwards [hone] with q hq
      rw [hq, one_mul]
    rw [hv] at hh
    convert hh.tsum_eq using 1
    apply tsum_congr
    intro y
    congr 1
    simp [B, rgIntegerDisplacement]
  have hh := jetLatticeFourier_convolution φ.latticeValue B hφ
    (jetSmoothKernel_lattice_summable f hf hz) q
  rw [jetSmoothKernel_latticeFourier f hf hz q hq] at hh
  have hfun : (fun a => ∑' y : ℤ × ℤ, B (a - y) * φ.latticeValue y) = φ.latticeValue := funext he
  rw [hfun] at hh
  exact hh.symm

/-- The first lattice Fourier series vanishes outside the exact
closed low ball, including momenta on the boundary of the chart. -/
theorem JetLowFunction.latticeFourier_eq_zero_of_radius_lt
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) (hRq : R < momentumNorm q) :
    jetLatticeFourier φ.latticeValue q = 0 := by
  obtain ⟨u, hRu, hu⟩ := exists_between (lt_min hRq hRπ)
  obtain ⟨f, hf, hz, hone, hzero⟩ := jetLow_smoothCutoff R u hR hRu (hu.trans_le (min_le_right _ _))
  have hfone : ∀ᵐ z ∂φ.spectralMeasure, f (jetSignedCoordinates α z) = 1 := by
    filter_upwards [φ.support] with z hz
    apply hone
    rwa [jetSignedCoordinates_euclidean_norm]
  have hh := φ.smoothFilter_mul_latticeFourier_eq_self hRπ.le hφ f hf hz hfone q hq
  rw [hzero q (hu.le.trans (min_le_left _ _)), zero_mul] at hh
  exact hh.symm

end TiltedIsing.Impl.RG
