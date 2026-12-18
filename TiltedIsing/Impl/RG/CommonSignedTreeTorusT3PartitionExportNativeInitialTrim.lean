-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers MeasureTheory Transfer Weak51
open scoped ENNReal

private theorem nativeInitialTaylorSampling_eq_outerSuccessor
    (O : AdaptedInfraredCutoffData) (r : ℕ) (z y : ℤ × ℤ) :
    let D := physicalNativeShellChart (movingNativeChart O)
    @jetTaylorSampling lastMode_commonF54SamplingKernel D.shell 0 r z y =
      @jetTaylorSampling lastMode_commonF54SamplingKernel O.shell 1 r z y := by
  intro D
  have hScale : infraredScale D.shell 0 = infraredScale O.shell 1 := by
    change (O.shell.dStar.val / 2) / (2 : ℝ) ^ 0 = O.shell.dStar.val / (2 : ℝ) ^ 1
    simp only [pow_zero, div_one, pow_one]
  have hInv : jetAdaptedMomentumInverse D = jetAdaptedMomentumInverse O := rfl
  unfold jetTaylorSampling
  rw [(lastMode_commonF54SamplingKernel_eq_on_chart D 0).1,
    (lastMode_commonF54SamplingKernel_eq_on_chart O 1).1]
  change (∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
    shellInverseFourierInterpolation
      (jetCircularSamplingCutoff (max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell 0)))
      (t • rgIntegerDisplacement z - rgIntegerDisplacement y)) = _
  change _ = ∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
    shellInverseFourierInterpolation
      (jetCircularSamplingCutoff (max 1 ‖jetAdaptedMomentumInverse O‖ * (2 * infraredScale O.shell 1)))
      (t • rgIntegerDisplacement z - rgIntegerDisplacement y)
  rw [hInv, hScale]

/-- The initial trim on the native chart is the first outgoing outer
trim. Both have the same scale and circular sampling kernel. -/
theorem nativeInitialF54Trim_eq_outerSuccessor
    (O : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) :
    let D := physicalNativeShellChart (movingNativeChart O)
    @JetKernel.trim (jetF54SamplingKernel D) p V D.shell 0 =
      @JetKernel.trim lastMode_commonF54SamplingKernel p V O.shell 1 := by
  intro D
  rw [← lastMode_commonF54Trim_eq_on_chart]
  have hSampling (r : ℕ) (z y : ℤ × ℤ) :
      @jetTaylorSampling lastMode_commonF54SamplingKernel D.shell 0 r z y =
        @jetTaylorSampling lastMode_commonF54SamplingKernel O.shell 1 r z y :=
    nativeInitialTaylorSampling_eq_outerSuccessor O r z y
  unfold JetKernel.trim
  congr 2
  funext n a z
  rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
  · simp only [JetKernel.quadraticTrimCoefficient, hSampling]
  · simp only [JetKernel.quarticTrimCoefficient, hSampling]

/-- Apply the selected calculus to the native initial trim using the
outer chart's first ordinary step. The incoming norm uses the native
scale and the square-root-of-two spatial reserve. -/
theorem nativeInitialF54Trim_norm_le_of_outerCalculus
    (O : AdaptedInfraredCutoffData) {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let s := infraredScale D.shell 0
    (@JetKernel.trim (jetF54SamplingKernel D) p V D.shell 0).normAt C.κ C.ρ s ≤
      ENNReal.ofReal C.cR * V.normAt (Real.sqrt 2 * C.κ) C.ρ s := by
  intro D s
  have hs : infraredScale O.shell 0 / 2 = s := by
    change (O.shell.dStar.val / (2 : ℝ) ^ 0) / 2 = (O.shell.dStar.val / 2) / (2 : ℝ) ^ 0
    simp only [pow_zero, div_one]
  have hout : infraredScale O.shell 1 = s := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, infraredScale_succ, hs]
  have hvalid : lastMode_commonF54SamplingKernel.Valid O.shell 1 :=
    (lastMode_commonF54SamplingKernel_eq_on_chart O 1).2.2.mpr (jetF54SamplingKernel_valid O 1)
  have h := @JetFlowCalculusBounds.trim_bound lastMode_commonF54SamplingKernel C hC O.shell 0 hvalid p V
  rw [JetKernel.pretrimNorm_eq_normAt_sqrt_two, hs, hout] at h
  rw [nativeInitialF54Trim_eq_outerSuccessor O V]
  exact h

end TiltedIsing.Impl.RG.Packet3
