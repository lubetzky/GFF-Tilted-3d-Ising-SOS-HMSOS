-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.RG.JetKernelTrimCoefficients
import Mathlib.Tactic

/-! # A single sampler for a family of adapted charts -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The plus linear symbol determines both coordinates of the adaptation. -/
theorem coefficientRgAdaptation_eq_of_shell_eq (D E : AdaptedInfraredCutoffData)
    (h : D.shell = E.shell) : D.A = E.A := by
  apply ContinuousLinearEquiv.ext
  funext q
  have he := (D.linear_plus_coordinates q).symm.trans
    ((congrArg (fun S => linearDispersion S 0 q) h).trans (E.linear_plus_coordinates q))
  exact Prod.ext (by simpa using congrArg Complex.re he)
    (by simpa using congrArg Complex.im he)

@[expose] noncomputable def coefficientRgReferenceSamplerFactor (S : InfraredShellData) : ℝ :=
  if h : ∃ D : AdaptedInfraredCutoffData, D.shell = S then
    max 1 ‖jetAdaptedMomentumInverse h.choose‖
  else 1

theorem coefficientRgReferenceSamplerFactor_le (S : InfraredShellData) :
    1 ≤ coefficientRgReferenceSamplerFactor S := by
  unfold coefficientRgReferenceSamplerFactor
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- The enlargement at a physical shell is the enlargement used by its
existing sampler. The value on shells without an adaptation is unused
in the reference flow. -/
theorem coefficientRgReferenceSamplerFactor_eq (D : AdaptedInfraredCutoffData) :
    coefficientRgReferenceSamplerFactor D.shell = max 1 ‖jetAdaptedMomentumInverse D‖ := by
  have h : ∃ E : AdaptedInfraredCutoffData, E.shell = D.shell := ⟨D, rfl⟩
  rw [coefficientRgReferenceSamplerFactor, dite_eq_left h]
  unfold jetAdaptedMomentumInverse
  rw [coefficientRgAdaptation_eq_of_shell_eq h.choose D h.choose_spec]

/-- The sampling family indexed by the shell data. This lets the
flow theorem choose one spatial radius and trimming constant before
it sees any adapted chart. -/
@[expose, instance_reducible] noncomputable def coefficientRgReferenceSampler : JetSamplingKernel :=
  JetSamplingKernel.ofCircularPlateau
    (fun d => shellInverseFourierInterpolation (jetCircularSamplingCutoff d))
    coefficientRgReferenceSamplerFactor coefficientRgReferenceSamplerFactor_le
    jetF54Sampling_continuous jetCircularSampling_row_bound (by
      intro R α φ d hd hR hchart z
      let m : JetMultiIndex := ⟨0, by simp⟩
      have hz : φ.jet m = φ := by
        change φ.iteratedDirectional (List.replicate 0 1 ++ List.replicate 0 Complex.I) = φ
        rfl
      simpa only [hz] using φ.jet_sampling_circularRadius hd hR hchart m z)

theorem coefficientRgReferenceSampler_kernel (D : AdaptedInfraredCutoffData) (k : ℕ) :
    coefficientRgReferenceSampler.kernel D.shell k = (jetF54SamplingKernel D).kernel D.shell k := by
  change shellInverseFourierInterpolation (jetCircularSamplingCutoff
      (coefficientRgReferenceSamplerFactor D.shell * (2 * infraredScale D.shell k))) =
    shellInverseFourierInterpolation (jetCircularSamplingCutoff
      (max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell k)))
  rw [coefficientRgReferenceSamplerFactor_eq]

theorem coefficientRgReferenceSampler_valid (D : AdaptedInfraredCutoffData) (k : ℕ) :
    coefficientRgReferenceSampler.Valid D.shell k := by
  change 2 * (coefficientRgReferenceSamplerFactor D.shell * (2 * infraredScale D.shell k)) < Real.pi
  rw [coefficientRgReferenceSamplerFactor_eq]
  exact jetF54SamplingKernel_valid D k

/-- Changing from the chart-local sampler to the single indexed sampler
leaves its trimming of any interaction at this chart exactly the same. -/
theorem coefficientRgReferenceSampler_trim (D : AdaptedInfraredCutoffData)
    (K : JetKernel D.shell.p) (k : ℕ) :
    @JetKernel.trim coefficientRgReferenceSampler _ K D.shell k =
      @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell k := by
  unfold JetKernel.trim
  apply congrArg (fun f => K.retainIrrelevant.add (JetKernel.ofRelative _ f))
  funext n a x
  rcases n with _ | _ | _ | _ | n <;>
    simp only [JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient,
      JetKernel.quarticTrimCoefficient, jetTaylorSampling, coefficientRgReferenceSampler_kernel]

/-- The sampled interaction at each prefix uses the same truncations on
the physical chart in either presentation of the sampler. -/
theorem coefficientRgReferenceSampler_flow (D : AdaptedInfraredCutoffData)
    (G : JetKernelIntegration D.shell.p) (H : JetKernelPrescribedHistory)
    (K : JetKernel D.shell.p) (j : ℕ) :
    @JetKernelIntegration.irrelevantFlow coefficientRgReferenceSampler _ G D.shell H K j =
      @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _ G D.shell H K j := by
  induction j with
  | zero => exact coefficientRgReferenceSampler_trim D K 0
  | succ j ih =>
    simp only [JetKernelIntegration.irrelevantFlow, ih, coefficientRgReferenceSampler_trim]

end TiltedIsing.Impl.RG
