-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPaths
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-!
# Smooth approximants for compactly supported Lipschitz tests

Convolving a compactly supported Lipschitz function with a normalized smooth bump preserves its
Lipschitz bound, preserves its integral, and converges uniformly as the bump radius shrinks. This
is the mollification step for the zero-extended Dirichlet sine modes in
`prop:physical-height-transfer#sobolev-extension`, §6.1 [`sec:quantitative-coordinate-change`] (proof ).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Convolution ContDiff NNReal Pointwise

/-- The smooth normalized bump of outer radius `r` on the diagonal coordinate plane. -/
noncomputable def coordinateChangeMollifierBump (r : ℝ) (hr : 0 < r) :
    ContDiffBump (0 : DiagonalPoint) :=
  ⟨r / 2, r, by linarith, by linarith⟩

/-- The convolution mollification by a normalized smooth bump of radius `r`. -/
noncomputable def coordinateChangeMollify
    (f : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) : DiagonalPoint → ℝ :=
  (coordinateChangeMollifierBump r hr).normed volume ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- A fixed smooth compactly supported unit-integral bump for choosing representatives modulo
constants in the sine-mode approximation. -/
noncomputable def coordinateChangeFixedUnitIntegralBump : DiagonalPoint → ℝ :=
  (coordinateChangeMollifierBump 1 (by norm_num)).normed volume

/-- The fixed representative bump is smooth, compactly supported, has integral one, and is
globally Lipschitz. -/
theorem coordinateChangeFixedUnitIntegralBump_properties :
    ContDiff ℝ ∞ coordinateChangeFixedUnitIntegralBump ∧
    HasCompactSupport coordinateChangeFixedUnitIntegralBump ∧
    (∫ x, coordinateChangeFixedUnitIntegralBump x ∂volume) = 1 ∧
    ∃ C : ℝ≥0, LipschitzWith C coordinateChangeFixedUnitIntegralBump := by
  let φ := coordinateChangeMollifierBump 1 (by norm_num)
  have hcont : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hcompact : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hinter : ∫ x, φ.normed volume x ∂volume = 1 := φ.integral_normed
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (f := φ.normed volume) hcompact hcont (by norm_num)
  exact ⟨hcont, hcompact, hinter, ⟨C, hC⟩⟩

/-- The support of a mollification lies within the radius-`r` neighborhood of the original
support. This makes one fixed compact support available for every mollification radius `r≤1`.
-/
theorem coordinateChangeMollify_support_subset_radius
    (f : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) :
    Function.support (coordinateChangeMollify f r hr) ⊆
      Metric.ball (0 : DiagonalPoint) r + Function.support f := by
  have hbump : Function.support
      ((coordinateChangeMollifierBump r hr).normed volume) ⊆
        Metric.ball (0 : DiagonalPoint) r := by
    rw [(coordinateChangeMollifierBump r hr).support_normed_eq]
    simp [coordinateChangeMollifierBump]
  change Function.support
      ((coordinateChangeMollifierBump r hr).normed volume ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ⊆ _
  exact (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans
    (Set.add_subset_add hbump (Set.Subset.rfl))

/-- Mollification is smooth and compactly supported whenever the original function is. -/
theorem coordinateChangeMollify_contDiff_hasCompactSupport
    (f : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (hcont : Continuous f) (hcompact : HasCompactSupport f) :
    ContDiff ℝ ∞ (coordinateChangeMollify f r hr) ∧
      HasCompactSupport (coordinateChangeMollify f r hr) := by
  let φ := coordinateChangeMollifierBump r hr
  have hφc : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hφsmooth : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hfLocal : LocallyIntegrable f volume := hcont.locallyIntegrable
  constructor
  · simpa [coordinateChangeMollify, φ] using
      hφc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφsmooth hfLocal
  · simpa [coordinateChangeMollify, φ] using
      hφc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcompact

/-- The mollified function keeps the original global Lipschitz constant. -/
theorem coordinateChangeMollify_lipschitz
    (f : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) (C : ℝ≥0)
    (hf : LipschitzWith C f) :
    LipschitzWith C (coordinateChangeMollify f r hr) := by
  let φ := coordinateChangeMollifierBump r hr
  let ρ := φ.normed volume
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    ext
    simp [ContinuousLinearMap.lsmul]
  have hρnonneg (t : DiagonalPoint) : 0 ≤ ρ t := φ.nonneg_normed t
  have hρint : ∫ t, ρ t ∂volume = 1 := φ.integral_normed
  have hρintg : Integrable ρ volume := φ.integrable_normed
  have hconv (x : DiagonalPoint) :
      coordinateChangeMollify f r hr x = ∫ t, f (x - t) * ρ t ∂volume := by
    rw [coordinateChangeMollify]
    rw [← convolution_flip]
    rw [hflip]
    rw [convolution_eq_swap]
    simp [ContinuousLinearMap.lsmul, ρ, φ]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, hconv x, hconv y]
  have hρcompact : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hix : Integrable (fun t : DiagonalPoint => f (x - t) * ρ t) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.continuous.comp (continuous_const.sub continuous_id)).mul φ.continuous_normed
    · exact HasCompactSupport.mul_left hρcompact
  have hiy : Integrable (fun t : DiagonalPoint => f (y - t) * ρ t) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.continuous.comp (continuous_const.sub continuous_id)).mul φ.continuous_normed
    · exact HasCompactSupport.mul_left hρcompact
  have hsub :
      (∫ t, f (x - t) * ρ t ∂volume) - ∫ t, f (y - t) * ρ t ∂volume =
        ∫ t, (f (x - t) - f (y - t)) * ρ t ∂volume := by
    rw [← integral_sub hix hiy]
    apply integral_congr_ae
    filter_upwards with t
    have hy : y - t = -t + y := by abel
    rw [hy]
    ring
  rw [hsub]
  have hpoint (t : DiagonalPoint) :
      |(f (x - t) - f (y - t)) * ρ t| ≤
        (C : ℝ) * dist x y * ρ t := by
    rw [abs_mul]
    have hLip := hf.dist_le_mul (x - t) (y - t)
    have hdist : dist (x - t) (y - t) = dist x y := by
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hdist] at hLip
    calc
      |f (x - t) - f (y - t)| * |ρ t| ≤ ((C : ℝ) * dist x y) * ρ t := by
        rw [abs_of_nonneg (hρnonneg t)]
        exact mul_le_mul_of_nonneg_right hLip (hρnonneg t)
      _ = _ := by ring
  have hdiffInt : Integrable (fun t : DiagonalPoint =>
      (f (x - t) - f (y - t)) * ρ t) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.continuous.comp (continuous_const.sub continuous_id)).sub
        (hf.continuous.comp (continuous_const.sub continuous_id)) |>.mul φ.continuous_normed
    · exact HasCompactSupport.mul_left hρcompact
  have habsInt := hdiffInt.abs
  have hboundInt : Integrable (fun t : DiagonalPoint =>
      (C : ℝ) * dist x y * ρ t) volume := by
    convert hρintg.const_mul ((C : ℝ) * dist x y) using 1 <;> ext t <;> ring
  have hle := integral_mono_ae habsInt hboundInt
    (Filter.Eventually.of_forall hpoint)
  calc
    |∫ t, (f (x - t) - f (y - t)) * ρ t ∂volume| ≤
        ∫ t, |(f (x - t) - f (y - t)) * ρ t| ∂volume :=
          abs_integral_le_integral_abs
    _ ≤ ∫ t, (C : ℝ) * dist x y * ρ t ∂volume := hle
    _ = (C : ℝ) * dist x y := by rw [integral_const_mul, hρint, mul_one]

/-- Uniform approximation estimate for a Lipschitz function by a radius-`r` mollification. -/
theorem coordinateChangeMollify_uniform_error
    (f : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) (C : ℝ≥0)
    (hf : LipschitzWith C f) (x : DiagonalPoint) :
    |coordinateChangeMollify f r hr x - f x| ≤ (C : ℝ) * r := by
  let φ := coordinateChangeMollifierBump r hr
  have hnear : ∀ y ∈ Metric.ball x r,
      dist (f y) (f x) ≤ (C : ℝ) * r := by
    intro y hy
    have hLip := hf.dist_le_mul y x
    have hdist : dist y x < r := Metric.mem_ball.mp hy
    have hmul : (C : ℝ) * dist y x ≤ (C : ℝ) * r :=
      mul_le_mul_of_nonneg_left hdist.le C.2
    exact hLip.trans hmul
  have h := φ.dist_normed_convolution_le (μ := volume) (x₀ := x)
    hf.continuous.aestronglyMeasurable hnear
  simpa [coordinateChangeMollify, φ, Real.dist_eq, abs_sub_comm] using h

/-- A realization-wise functional bounded by the uniform norm extends the smooth-test estimate
to a compactly supported Lipschitz target. This is the deterministic passage from the smooth
test family to a zero-extended sine mode: the continuity constant is the local `L¹` norm of the
error density, while the test bound is uniform over all mollifications. -/
theorem coordinateChangeMollify_extend_uniformTest_bound
    (T : (DiagonalPoint → ℝ) → ℝ) (f : DiagonalPoint → ℝ)
    (B C D : ℝ≥0) (hf : LipschitzWith C f)
    (hTcont : ∀ g₁ g₂ ε, 0 ≤ ε →
      (∀ x, |g₁ x - g₂ x| ≤ ε) →
      |T g₁ - T g₂| ≤ (B : ℝ) * ε)
    (hTbound : ∀ r hr, |T (coordinateChangeMollify f r hr)| ≤ D) :
    |T f| ≤ D := by
  by_contra h
  have hgap : 0 < |T f| - (D : ℝ) := by
    have hgt : (D : ℝ) < |T f| := lt_of_not_ge h
    linarith
  let r : ℝ := (|T f| - (D : ℝ)) /
    (2 * ((B : ℝ) * (C : ℝ) + 1))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hδ : 0 ≤ (C : ℝ) * r := mul_nonneg C.2 hr.le
  have happrox (x : DiagonalPoint) :
      |coordinateChangeMollify f r hr x - f x| ≤ (C : ℝ) * r :=
    coordinateChangeMollify_uniform_error f r hr C hf x
  have hT := hTcont (coordinateChangeMollify f r hr) f ((C : ℝ) * r) hδ
    (fun x => by simpa only [abs_sub_comm] using happrox x)
  have hbound := hTbound r hr
  have htriangle : |T f| ≤ (B : ℝ) * ((C : ℝ) * r) + (D : ℝ) := by
    calc
      |T f| = |(T f - T (coordinateChangeMollify f r hr)) +
          T (coordinateChangeMollify f r hr)| := by ring_nf
      _ ≤ |T f - T (coordinateChangeMollify f r hr)| +
          |T (coordinateChangeMollify f r hr)| := abs_add_le _ _
      _ ≤ (B : ℝ) * ((C : ℝ) * r) + (D : ℝ) := add_le_add
        (by simpa [abs_sub_comm] using hT) hbound
  have hsmall : (B : ℝ) * ((C : ℝ) * r) < |T f| - (D : ℝ) := by
    have hden : 0 < 2 * ((B : ℝ) * (C : ℝ) + 1) := by positivity
    have hBC : 0 ≤ (B : ℝ) * (C : ℝ) := mul_nonneg B.2 C.2
    calc
      (B : ℝ) * ((C : ℝ) * r) = ((B : ℝ) * (C : ℝ)) * r := by ring
      _ = ((B : ℝ) * (C : ℝ)) * (|T f| - (D : ℝ)) /
          (2 * ((B : ℝ) * (C : ℝ) + 1)) := by dsimp [r]; ring
      _ < |T f| - (D : ℝ) := by
        apply (div_lt_iff₀ hden).2
        nlinarith [hgap, hBC]
  linarith

/-- Integration commutes with mollification for compactly supported continuous functions; in
particular, mean-zero tests stay mean-zero. -/
theorem coordinateChangeMollify_integral
    (f : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (hcont : Continuous f) (hcompact : HasCompactSupport f) :
    ∫ x, coordinateChangeMollify f r hr x ∂volume = ∫ x, f x ∂volume := by
  let φ := coordinateChangeMollifierBump r hr
  have hφ : Integrable (φ.normed volume) volume := φ.integrable_normed
  have hf : Integrable f volume := hcont.integrable_of_hasCompactSupport hcompact
  rw [coordinateChangeMollify,
    integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφ hf]
  simp [φ.integral_normed]

/-- The mollified representative after subtracting its integral against a fixed unit-mass bump.
This is the mean-zero representative used to test distributions modulo constants. -/
noncomputable def coordinateChangeMollifyMeanZero
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) : DiagonalPoint → ℝ :=
  coordinateChangeMollify f r hr - (∫ y, f y ∂volume) • η

/-- Mean subtraction preserves smoothness and compact support. -/
theorem coordinateChangeMollifyMeanZero_contDiff_hasCompactSupport
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ContDiff ℝ ∞ (coordinateChangeMollifyMeanZero f η r hr) ∧
      HasCompactSupport (coordinateChangeMollifyMeanZero f η r hr) := by
  obtain ⟨hsm, hsc⟩ := coordinateChangeMollify_contDiff_hasCompactSupport
    f r hr hf hfc
  constructor
  · change ContDiff ℝ ∞ (coordinateChangeMollify f r hr -
      (∫ x, f x ∂volume) • η)
    exact hsm.sub (contDiff_const.smul hη)
  · change HasCompactSupport (coordinateChangeMollify f r hr -
      (∫ x, f x ∂volume) • η)
    have hscaled : HasCompactSupport ((∫ x, f x ∂volume) • η) :=
      HasCompactSupport.smul_left (f := fun _ : DiagonalPoint => ∫ x, f x ∂volume) hηc
    exact hsc.sub hscaled

/-- The fixed-bump correction makes every mollified representative have integral zero. -/
theorem coordinateChangeMollifyMeanZero_integral
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηint : ∫ x, η x ∂volume = 1) :
    ∫ x, coordinateChangeMollifyMeanZero f η r hr x ∂volume = 0 := by
  obtain ⟨hsm, hsc⟩ := coordinateChangeMollify_contDiff_hasCompactSupport
    f r hr hf hfc
  have hmInt : Integrable (coordinateChangeMollify f r hr) volume :=
    hsm.continuous.integrable_of_hasCompactSupport hsc
  have hηInt : Integrable η volume := hη.integrable_of_hasCompactSupport hηc
  change ∫ x, coordinateChangeMollify f r hr x -
      (∫ y, f y ∂volume) * η x ∂volume = 0
  rw [integral_sub hmInt (hηInt.const_mul (∫ x, f x ∂volume))]
  rw [coordinateChangeMollify_integral f r hr hf hfc, integral_const_mul, hηint]
  ring

/-- Mean subtraction adds only a fixed Lipschitz correction to the mollified mode. -/
theorem coordinateChangeMollifyMeanZero_lipschitz
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (C Cη : ℝ≥0) (hf : LipschitzWith C f) (hη : LipschitzWith Cη η) :
    LipschitzWith (C + Real.toNNReal |∫ x, f x ∂volume| * Cη)
      (coordinateChangeMollifyMeanZero f η r hr) := by
  have hmoll := coordinateChangeMollify_lipschitz f r hr C hf
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have hm : |coordinateChangeMollify f r hr x -
      coordinateChangeMollify f r hr y| ≤ (C : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using hmoll.dist_le_mul x y
  have hηdist : |η x - η y| ≤ (Cη : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using hη.dist_le_mul x y
  have hscale : |(∫ z, f z ∂volume) * η x - (∫ z, f z ∂volume) * η y| ≤
      ((Real.toNNReal |∫ x, f x ∂volume| : ℝ) * Cη) * dist x y := by
    rw [show (∫ z, f z ∂volume) * η x - (∫ z, f z ∂volume) * η y =
      (∫ z, f z ∂volume) * (η x - η y) by ring, abs_mul]
    calc
      |∫ z, f z ∂volume| * |η x - η y| ≤
          |∫ z, f z ∂volume| * ((Cη : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hηdist (abs_nonneg _)
      _ = ((Real.toNNReal |∫ z, f z ∂volume| : ℝ) * Cη) * dist x y := by
        have hto : (Real.toNNReal |∫ x, f x ∂volume| : ℝ) =
            |∫ x, f x ∂volume| := by
          rw [Real.toNNReal_of_nonneg (abs_nonneg _)]
          rfl
        rw [hto]
        ring
  change |(coordinateChangeMollify f r hr x - (∫ z, f z ∂volume) * η x) -
      (coordinateChangeMollify f r hr y - (∫ z, f z ∂volume) * η y)| ≤
        ((C : ℝ) +
          (Real.toNNReal |∫ x, f x ∂volume| * Cη : ℝ)) * dist x y
  calc
    |(coordinateChangeMollify f r hr x - (∫ z, f z ∂volume) * η x) -
        (coordinateChangeMollify f r hr y - (∫ z, f z ∂volume) * η y)| ≤
      |coordinateChangeMollify f r hr x - coordinateChangeMollify f r hr y| +
        |(∫ z, f z ∂volume) * η x - (∫ z, f z ∂volume) * η y| := by
      have htri := abs_sub_le
        (coordinateChangeMollify f r hr x - coordinateChangeMollify f r hr y)
        (0 : ℝ)
        ((∫ z, f z ∂volume) * η x - (∫ z, f z ∂volume) * η y)
      calc
        _ = |(coordinateChangeMollify f r hr x - coordinateChangeMollify f r hr y) -
            ((∫ z, f z ∂volume) * η x - (∫ z, f z ∂volume) * η y)| := by
              congr 1 <;> ring
        _ ≤ _ := by simpa [abs_sub_comm] using htri
    _ ≤ ((C : ℝ) +
        (Real.toNNReal |∫ x, f x ∂volume| * Cη : ℝ)) * dist x y := by
      calc
        _ ≤ (C : ℝ) * dist x y +
            ((Real.toNNReal |∫ z, f z ∂volume| : ℝ) * Cη) * dist x y :=
          add_le_add hm hscale
        _ = ((C + Real.toNNReal |∫ z, f z ∂volume| * Cη : ℝ)) * dist x y := by ring

/-- Uniform approximation to the original representative with the same mean subtraction. -/
theorem coordinateChangeMollifyMeanZero_uniform_error
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) (C : ℝ≥0)
    (hf : LipschitzWith C f) (x : DiagonalPoint) :
    |coordinateChangeMollifyMeanZero f η r hr x -
      (f x - (∫ y, f y ∂volume) * η x)| ≤ (C : ℝ) * r := by
  change |(coordinateChangeMollify f r hr x - (∫ y, f y ∂volume) * η x) -
    (f x - (∫ y, f y ∂volume) * η x)| ≤ (C : ℝ) * r
  calc
    _ = |coordinateChangeMollify f r hr x - f x| := by congr 1 <;> ring
    _ ≤ (C : ℝ) * r := coordinateChangeMollify_uniform_error f r hr C hf x

/-! ### HELPER Statement — uniform Lipschitz mollification

`coordinateChangeMollify_uniform_error` states, verbatim:

```lean
theorem coordinateChangeMollify_uniform_error
 (f: DiagonalPoint → ℝ) (r: ℝ) (hr: 0 < r) (C: ℝ≥0)
 (hf: LipschitzWith C f) (x: DiagonalPoint):
 |coordinateChangeMollify f r hr x - f x| ≤ (C: ℝ) * r
```

- `f` is the zero-extended Lipschitz sine mode; `C` is its scale-dependent Lipschitz constant.
- `r` is the mollifier radius. The estimates above prove that the approximants are smooth,
 compactly supported, retain Lipschitz constant `C`, preserve the integral, and converge
 uniformly as `r→0`.
- The support enlargement is the compact Minkowski sum of the original support and the radius-`r`
 closed ball; for `r≤1` it lies in one fixed compact set.
- Source: §6.1 [`sec:quantitative-coordinate-change`]; proof.
-/

/-! ### HELPER Statement — mean-zero mollified representatives

The fixed-bump correction is needed because the support event tests only integral-zero functions.
For `coordinateChangeMollifyMeanZero`, the integral subtracted from a Lipschitz mode is multiplied
by a fixed smooth compactly supported function `η` of integral one. The four declarations below
prove smoothness and compact support, zero integral, the Lipschitz bound
`C + toNNReal |∫ f| * Cη`, and uniform convergence to `f - (∫ f)η` with error `C r`.

```lean
noncomputable def coordinateChangeMollifyMeanZero
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) : DiagonalPoint → ℝ :=
  coordinateChangeMollify f r hr - (∫ y, f y ∂volume) • η

theorem coordinateChangeMollifyMeanZero_contDiff_hasCompactSupport
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ContDiff ℝ ∞ (coordinateChangeMollifyMeanZero f η r hr) ∧
      HasCompactSupport (coordinateChangeMollifyMeanZero f η r hr)

theorem coordinateChangeMollifyMeanZero_integral
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηint : ∫ x, η x ∂volume = 1) :
    ∫ x, coordinateChangeMollifyMeanZero f η r hr x ∂volume = 0

theorem coordinateChangeMollifyMeanZero_lipschitz
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r)
    (C Cη : ℝ≥0) (hf : LipschitzWith C f) (hη : LipschitzWith Cη η) :
    LipschitzWith (C + Real.toNNReal |∫ x, f x ∂volume| * Cη)
      (coordinateChangeMollifyMeanZero f η r hr)

theorem coordinateChangeMollifyMeanZero_uniform_error
    (f η : DiagonalPoint → ℝ) (r : ℝ) (hr : 0 < r) (C : ℝ≥0)
    (hf : LipschitzWith C f) (x : DiagonalPoint) :
    |coordinateChangeMollifyMeanZero f η r hr x -
      (f x - (∫ y, f y ∂volume) * η x)| ≤ (C : ℝ) * r
```

These are mollification helpers for Proposition 6.6 [`prop:physical-height-transfer`], not declarations of its
complete local Sobolev clause.
-/

end TiltedIsing.Impl.Transfer

end
