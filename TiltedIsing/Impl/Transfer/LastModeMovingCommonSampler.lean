-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # A single circular sampler on all adapted shell records -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem lastMode_adaptedInverse_eq_of_shell_eq
    {D D' : AdaptedInfraredCutoffData} (h : D.shell = D'.shell) :
    jetAdaptedMomentumInverse D = jetAdaptedMomentumInverse D' := by
  have hA : D.A = D'.A := by
    apply ContinuousLinearEquiv.ext
    funext u
    have hplus := congrArg (fun S => linearDispersion S 0 u) h
    rw [D.linear_plus_coordinates, D'.linear_plus_coordinates] at hplus
    exact Prod.ext (by simpa using congrArg Complex.re hplus)
      (by simpa using congrArg Complex.im hplus)
  unfold jetAdaptedMomentumInverse
  rw [hA]

/-- The enlargement factor determined by the linear jet of a shell datum. -/
@[expose] noncomputable def lastMode_circularSamplingFactor (S : InfraredShellData) : ℝ :=
  open Classical in
  if h : ∃ D : AdaptedInfraredCutoffData, D.shell = S then
    max 1 ‖jetAdaptedMomentumInverse h.choose‖
  else 1

/-- The circular plateau includes the unadapted radius. -/
theorem lastMode_circularSamplingFactor_ge_one (S : InfraredShellData) :
    1 ≤ lastMode_circularSamplingFactor S := by
  unfold lastMode_circularSamplingFactor
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private theorem lastMode_circularSamplingFactor_eq (D : AdaptedInfraredCutoffData) :
    lastMode_circularSamplingFactor D.shell = max 1 ‖jetAdaptedMomentumInverse D‖ := by
  have h : ∃ D' : AdaptedInfraredCutoffData, D'.shell = D.shell := ⟨D, rfl⟩
  unfold lastMode_circularSamplingFactor
  rw [dite_eq_left h, lastMode_adaptedInverse_eq_of_shell_eq (Classical.choose_spec h)]

/-- Use the enclosing circle on every adapted shell datum. The
circular projection depends only on the shell's positive-flavor linear
jet; the choice of a record carrying this jet does not affect it. On
shell data outside the adapted domain the circular radius is the
ordinary unadapted radius. -/
@[expose, instance_reducible] noncomputable def lastMode_commonF54SamplingKernel : JetSamplingKernel :=
  JetSamplingKernel.ofCircularPlateau
    (fun d => shellInverseFourierInterpolation (jetCircularSamplingCutoff d))
    lastMode_circularSamplingFactor lastMode_circularSamplingFactor_ge_one
    jetF54Sampling_continuous jetCircularSampling_row_bound (by
      intro R α φ d hd hR hchart z
      let m : JetMultiIndex := ⟨0, by simp⟩
      have hz : φ.jet m = φ := by
        change φ.iteratedDirectional (List.replicate 0 1 ++ List.replicate 0 Complex.I) = φ
        rfl
      simpa only [hz] using φ.jet_sampling_circularRadius hd hR hchart m z)

/-- On the actual adapted shell, the family sampler and the chartwise
sampler have the same kernel, plateau and validity condition. -/
theorem lastMode_commonF54SamplingKernel_eq_on_chart (D : AdaptedInfraredCutoffData) (j : ℕ) :
    lastMode_commonF54SamplingKernel.kernel D.shell j = (jetF54SamplingKernel D).kernel D.shell j ∧
    lastMode_commonF54SamplingKernel.plateau D.shell j = (jetF54SamplingKernel D).plateau D.shell j ∧
    (lastMode_commonF54SamplingKernel.Valid D.shell j ↔ (jetF54SamplingKernel D).Valid D.shell j) := by
  let a := lastMode_circularSamplingFactor D.shell * (2 * infraredScale D.shell j)
  let b := max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell j)
  have hab : a = b := by simp only [a, b, lastMode_circularSamplingFactor_eq]
  change shellInverseFourierInterpolation (jetCircularSamplingCutoff a) =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff b) ∧
    a = b ∧ (2 * a < Real.pi ↔ 2 * b < Real.pi)
  rw [hab]
  exact ⟨rfl, rfl, Iff.rfl⟩

end TiltedIsing.Impl.Transfer
