-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingRow
import Mathlib.Tactic

/-! # Sampling data for the Taylor remainders

The sampling identity and the trimming bound hold with the sampling plateau independent of
the engineering scale. The weighted row bound always uses the
original shell scale.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The sampler used by the Taylor remainder, with exactness on its
plateau and a uniform weighted absolute row bound at every real offset.
Validity at the initial scale supplies validity on every later shell. -/
class JetSamplingKernel where
  kernel : InfraredShellData → ℕ → (ℝ × ℝ) → ℂ
  plateau : InfraredShellData → ℕ → ℝ
  Valid : InfraredShellData → ℕ → Prop
  valid_of_zero : ∀ D, Valid D 0 → ∀ k, Valid D k
  continuous : ∀ D k, Continuous (kernel D k)
  row_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ D k, Valid D k →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ z : ℝ × ℝ,
        (∑' y : ℤ × ℤ, ‖kernel D k (z - rgIntegerDisplacement y)‖ₑ *
          ENNReal.ofReal (Real.exp (κ * Real.sqrt
            (infraredScale D k * ‖z - rgIntegerDisplacement y‖)))) ≤ ENNReal.ofReal C
  exact_on_plateau :
    ∀ {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) D k,
      Valid D k → R ≤ plateau D k → R ≤ Real.pi → ∀ z : ℂ,
        HasSum (fun y : Fin 2 → ℤ =>
          kernel D k ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
            φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) (φ.value z)

/-- The original circular sampler, retained as the default for the
specialized circular API. -/
@[expose] noncomputable instance (priority := low) jetCircularSamplingKernel :
    JetSamplingKernel where
  kernel D k := shellInverseFourierInterpolation (renormalizedExternalCutoff D k)
  plateau D k := 2 * infraredScale D k
  Valid D k := 2 * infraredScale D k ≤ 1
  valid_of_zero D h0 k := by
    have h := infraredScale_le_dStar D k
    have hz : infraredScale D 0 = D.dStar.val := by simp [infraredScale]
    rw [hz] at h0
    linarith
  continuous := jetSampling_continuous
  row_bound := jetSampling_row_bound
  exact_on_plateau φ D k _ hR hπ z := φ.sampling D k hR hπ z

end TiltedIsing.Impl.RG
