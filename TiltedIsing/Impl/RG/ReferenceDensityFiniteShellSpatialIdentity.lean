-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityContinuumShellTelescoping
public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenLimit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Finite spatial windows of the reference continuum shells

The shell kernels are Riemann-box integrals of compactly supported multipliers. This module
identifies those integrals with full inverse Fourier integrals and records the exact finite-window
Fourier formula used in the companion spatial Cauchy-convolution calculation
(§5.7.3 [`sec:height-gaussianity`]).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The Riemann-box definition of a continuum shell is its full inverse Fourier integral. -/
theorem referenceDensityContinuumShellKernel_eq_inverseFourier
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityContinuumShellKernel h chirality x =
      shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality) (-x) := by
  let F := referenceDensityShellRiemannIntegrand h chirality x
  have hsupport := referenceDensityShellRiemannIntegrand_support_subset_box h chirality x
  have hset : (∫ z in referenceDensityShellRiemannBox h, F z) = ∫ z, F z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      exact (Function.support_subset_iff'.mp hsupport) z hz)
  have hcoord := (volume_preserving_finTwoArrow ℝ).integral_comp'
    (fun q : ℝ × ℝ => F (MeasurableEquiv.finTwoArrow.symm q))
  change (∫ z : Fin 2 → ℝ, F z) =
    ∫ q : ℝ × ℝ, F (MeasurableEquiv.finTwoArrow.symm q)
      ∂(volume.prod volume) at hcoord
  have hphase (q : ℝ × ℝ) :
      referenceDensityShellRiemannIntegrand h chirality x
          (MeasurableEquiv.finTwoArrow.symm q) =
        referenceDensityShellProfilePropagator h chirality q *
          Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ)) := by
    change referenceDensityShellProfilePropagator h chirality q *
        Complex.exp (-Complex.I *
          (((q.1 * x.1 + q.2 * x.2 : ℝ) : ℂ))) =
      referenceDensityShellProfilePropagator h chirality q *
        Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ))
    congr 1
    congr 1
    simp [momentumPairing]
    ring
  have hconverted :
      (∫ q : ℝ × ℝ, F (MeasurableEquiv.finTwoArrow.symm q)
        ∂(volume.prod volume)) =
        ∫ q : ℝ × ℝ,
          referenceDensityShellProfilePropagator h chirality q *
            Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ))
          ∂(volume.prod volume) := by
    apply integral_congr_ae
    filter_upwards [] with q
    exact hphase q
  unfold referenceDensityContinuumShellKernel shellInverseFourierInterpolation
  rw [hset, hcoord]
  rw [hconverted]
  have hnorm : (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring]
  rw [hnorm]
  simp only [RCLike.real_smul_eq_coe_mul]
  congr 1
  all_goals first
    | exact Complex.ofReal_inv _
    | exact (Complex.ofReal_inv _).symm

/-- Every odd continuum shell kernel vanishes at the collision point. -/
theorem referenceDensityContinuumShellKernel_zero
    (h : ℤ) (chirality : Bool) :
    referenceDensityContinuumShellKernel h chirality (0, 0) = 0 := by
  rw [referenceDensityContinuumShellKernel_eq_inverseFourier]
  let z := shellInverseFourierInterpolation
    (referenceDensityShellProfilePropagator h chirality) (0, 0)
  have hodd : z = -z := by
    dsimp [z]
    simpa using shellInverseFourierInterpolation_odd_of_odd
      (referenceDensityShellProfilePropagator h chirality)
      (referenceDensityShellProfilePropagator_odd h chirality) (0, 0)
  have hadd : z + z = 0 := (eq_neg_iff_add_eq_zero).mp hodd
  have htwo : (2 : ℂ) * z = 0 := by simpa [two_mul] using hadd
  simpa [z] using (mul_eq_zero.mp htwo).resolve_left (by norm_num)

private theorem referenceDensityShellInverseFourier_add
    {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun q => f q + g q) x =
      shellInverseFourierInterpolation f x + shellInverseFourierInterpolation g x := by
  have hphase : Continuous (fun q : ℝ × ℝ =>
      Complex.exp (Complex.I * (momentumPairing q x : ℂ))) := by
    fun_prop [momentumPairing]
  have hi (u : ℝ × ℝ → ℂ) (hu : Continuous u) (hc : HasCompactSupport u) :
      Integrable (fun q => u q * Complex.exp
        (Complex.I * (momentumPairing q x : ℂ))) (volume.prod volume) :=
    (hu.mul hphase).integrable_of_hasCompactSupport hc.mul_right
  unfold shellInverseFourierInterpolation
  simp_rw [add_mul]
  rw [integral_add (hi f hf hfc) (hi g hg hgc), smul_add]

/-- The full inverse Fourier interpolation commutes with finite sums of the reference shell
multipliers. -/
private theorem referenceDensityShellInverseFourier_sum_range
    (h₀ : ℤ) (n : ℕ) (chirality : Bool) (x : ℝ × ℝ) :
    (∑ i ∈ Finset.range n,
      shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality) x) =
      shellInverseFourierInterpolation
        (fun q => ∑ i ∈ Finset.range n,
          referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) x := by
  have hcont (m : ℕ) : Continuous (fun q : ℝ × ℝ =>
      ∑ i ∈ Finset.range m,
        referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) := by
    induction m with
    | zero => exact continuous_const
    | succ m ih =>
        have heq : (fun q : ℝ × ℝ =>
            ∑ i ∈ Finset.range (m + 1),
              referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) =
          (fun q => ∑ i ∈ Finset.range m,
              referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) +
            referenceDensityShellProfilePropagator (h₀ + (m : ℤ)) chirality := by
          funext q
          simp [Finset.sum_range_succ]
        rw [heq]
        exact ih.add ((referenceDensityShellProfilePropagator_contDiff
          (h₀ + (m : ℤ)) chirality).continuous)
  have hcompact (m : ℕ) : HasCompactSupport (fun q : ℝ × ℝ =>
      ∑ i ∈ Finset.range m,
        referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) := by
    induction m with
    | zero => exact HasCompactSupport.zero
    | succ m ih =>
        have heq : (fun q : ℝ × ℝ =>
            ∑ i ∈ Finset.range (m + 1),
              referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) =
          (fun q => ∑ i ∈ Finset.range m,
              referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) +
            referenceDensityShellProfilePropagator (h₀ + (m : ℤ)) chirality := by
          funext q
          simp [Finset.sum_range_succ]
        rw [heq]
        exact ih.add (referenceDensityShellProfilePropagator_hasCompactSupport
          (h₀ + (m : ℤ)) chirality)
  induction n with
  | zero => simp [shellInverseFourierInterpolation]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsumfun : (fun q : ℝ × ℝ =>
          ∑ i ∈ Finset.range (n + 1),
            referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) =
        (fun q => (∑ i ∈ Finset.range n,
            referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) +
          referenceDensityShellProfilePropagator (h₀ + (n : ℤ)) chirality q) := by
        funext q
        simp [Finset.sum_range_succ]
      rw [hsumfun]
      rw [referenceDensityShellInverseFourier_add (hcont n)
        ((referenceDensityShellProfilePropagator_contDiff
          (h₀ + (n : ℤ)) chirality).continuous) (hcompact n)
        (referenceDensityShellProfilePropagator_hasCompactSupport
          (h₀ + (n : ℤ)) chirality) x]
      rw [ih]

/-- Every finite consecutive spatial shell window is the inverse Fourier integral of the
telescoped endpoint multiplier. The inverse-transform evaluation point is `-x` because the
continuum Riemann integrand uses the negative spatial phase. -/
theorem referenceDensityContinuumShellKernel_sum_range_eq_inverseFourier
    (x : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityContinuumShellKernel (h₀ + (i : ℤ)) chirality x) =
      shellInverseFourierInterpolation
        (fun q =>
          (((referenceDensityPlanarCumulativeCutoff (h₀ + (n : ℤ) - 1) q -
            referenceDensityPlanarCumulativeCutoff (h₀ - 1) q : ℝ) : ℂ) /
              referenceDensityShellDispersion chirality q)) (-x) := by
  calc
    _ = ∑ i ∈ Finset.range n,
          shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality) (-x) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact referenceDensityContinuumShellKernel_eq_inverseFourier
            (h₀ + (i : ℤ)) chirality x
    _ = shellInverseFourierInterpolation
          (fun q => ∑ i ∈ Finset.range n,
            referenceDensityShellProfilePropagator (h₀ + (i : ℤ)) chirality q) (-x) :=
          referenceDensityShellInverseFourier_sum_range h₀ n chirality (-x)
    _ = _ := by
          congr 1
          funext q
          exact referenceDensityShellProfilePropagator_sum_range q h₀ n chirality

/-- The finite shell window also vanishes at the collision point, with no endpoint restriction. -/
theorem referenceDensityContinuumShellKernel_sum_range_zero
    (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityContinuumShellKernel (h₀ + (i : ℤ)) chirality (0, 0)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact referenceDensityContinuumShellKernel_zero (h₀ + (i : ℤ)) chirality

/-! ### Supporting statements — collision values

```lean
theorem referenceDensityContinuumShellKernel_zero
    (h : ℤ) (chirality : Bool) :
    referenceDensityContinuumShellKernel h chirality (0, 0) = 0

theorem referenceDensityContinuumShellKernel_sum_range_zero
    (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityContinuumShellKernel (h₀ + (i : ℤ)) chirality (0, 0)) = 0
```

- Scale, chirality, and finite window appear as `h`, `chirality`, `h₀`, and `n`.
- The collision point is `(0, 0)`.
- Conclusion: oddness makes each shell, and hence each finite window, vanish at the collision.
 -/

/-! ### Finite spatial shell window

```lean
theorem referenceDensityContinuumShellKernel_sum_range_eq_inverseFourier
    (x : ℝ × ℝ) (h₀ : ℤ) (n : ℕ) (chirality : Bool) :
    (∑ i ∈ Finset.range n,
      referenceDensityContinuumShellKernel (h₀ + (i : ℤ)) chirality x) =
      shellInverseFourierInterpolation
        (fun q =>
          (((referenceDensityPlanarCumulativeCutoff (h₀ + (n : ℤ) - 1) q -
            referenceDensityPlanarCumulativeCutoff (h₀ - 1) q : ℝ) : ℂ) /
              referenceDensityShellDispersion chirality q)) (-x)
```

- Point and chirality: `x` is the spatial lift and `chirality` selects the chiral symbol.
- Shell window: `h₀` and `n` enumerate the consecutive scales `h₀` through `h₀+n-1`.
- Conclusion: the finite spatial shell sum is exactly the full inverse Fourier transform of the
  telescoped cutoff multiplier, including the phase convention used by the Riemann-box kernel.
 -/

end TiltedIsing.Impl.RG
