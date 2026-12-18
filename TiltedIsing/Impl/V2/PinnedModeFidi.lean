-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
public import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
public import TiltedIsing.Frozen.V2.Defs.LocalFieldMeasurable
public import TiltedIsing.Frozen.V2.Defs.PinnedMode
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Finite-dimensional convergence of pinned window coordinates -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff

namespace TiltedIsing.V2

/-- A pinned window mode is a smooth compactly supported test of integral zero. -/
theorem pinnedMode_test {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ u, ψ u = 1)
    {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ) (s : ℝ) (j : ℕ)
    (i : (ℤ × ℤ) × Bool) :
    ContDiff ℝ ∞ (pinnedMode s ψ χ j i) ∧ HasCompactSupport (pinnedMode s ψ χ j i) ∧
      ∫ u, pinnedMode s ψ χ j i u = 0 := by
  have hphase : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) =>
      2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / (4 * ((j : ℝ) + 2))) := by
    fun_prop
  have hw : ContDiff ℝ ∞ (windowMode χ j i) := by
    unfold windowMode
    cases hi : i.2
    · simp only [Bool.false_eq_true, ite_false]
      exact (hχ j).1.mul (Real.contDiff_cos.comp hphase)
    · simp only [ite_true]
      exact (hχ j).1.mul (Real.contDiff_sin.comp hphase)
  let R : ℝ := 2 * ((j : ℝ) + 2)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hχc : HasCompactSupport (χ j) := by
    refine (hbox.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))).of_isClosed_subset
      isClosed_closure ?_
    intro u hu
    refine ⟨WithLp.ofLp u, ?_, rfl⟩
    intro a _
    obtain ⟨hl, hr⟩ := abs_lt.mp ((hχ j).2.2 hu a)
    exact ⟨hl.le, hr.le⟩
  have hwc : HasCompactSupport (windowMode χ j i) := by
    unfold windowMode
    exact hχc.mul_right
  have hwi : Integrable (windowMode χ j i) := hw.continuous.integrable_of_hasCompactSupport hwc
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  let c := ∫ v, windowMode χ j i v
  change ContDiff ℝ ∞ (fun u => modeWeight s i.1 * (windowMode χ j i u - c * ψ u)) ∧
    HasCompactSupport (fun u => modeWeight s i.1 * (windowMode χ j i u - c * ψ u)) ∧
    ∫ u, modeWeight s i.1 * (windowMode χ j i u - c * ψ u) = 0
  refine ⟨contDiff_const.mul (hw.sub (contDiff_const.mul hψ)), ?_, ?_⟩
  · exact (hwc.sub (hψc.mul_left (f := fun _ => c))).mul_left
  · rw [integral_const_mul, integral_sub hwi (hψi.const_mul c), integral_const_mul,
      hψ1, mul_one, sub_self, mul_zero]

/-- Pinned window coordinates converge jointly to the GFF pairings on the same modes. -/
theorem pinnedFidi_tendstoInDistribution (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) {σ : ℝ}
    {L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} (hgff : HasGFFScalingLimit μ σ L)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ u, ψ u = 1) {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ)
    {s : ℝ} (X : ℕ+ → (ℤ × ℤ → ℤ) → LocalField s χ)
    (hX : ∀ k h j i, (X k h).coord j i =
      testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode s ψ χ j i) h)
    (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)) :
    TendstoInDistribution (fun k h ↦ (WithLp.toLp 2 (fun a ↦ (X k h).coord (ji a).1 (ji a).2) :
        EuclideanSpace ℝ (Fin m))) atTop id (fun _ ↦ (μ : Measure (ℤ × ℤ → ℤ)))
      (multivariateGaussian 0 (Matrix.of fun a b ↦ gffCovariance σ L
        (pinnedMode s ψ χ (ji a).1 (ji a).2) (pinnedMode s ψ χ (ji b).1 (ji b).2))) := by
  let f (a : Fin m) := pinnedMode s ψ χ (ji a).1 (ji a).2
  have hf (a : Fin m) := pinnedMode_test hψ hψc hψ1 hχ s (ji a).1 (ji a).2
  have heq :
      (fun k h ↦ (WithLp.toLp 2 (fun a ↦ (X k h).coord (ji a).1 (ji a).2) :
        EuclideanSpace ℝ (Fin m))) =
      (fun k h ↦ (WithLp.toLp 2 (fun a ↦ testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (f a) h) :
        EuclideanSpace ℝ (Fin m))) := by
    funext k h
    simp only [hX, f]
  rw [heq]
  exact (hgff m f hf).2

end TiltedIsing.V2

end
