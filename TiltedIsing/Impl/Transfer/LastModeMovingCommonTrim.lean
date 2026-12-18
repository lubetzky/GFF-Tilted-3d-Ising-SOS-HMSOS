-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
public import TiltedIsing.Impl.RG.JetKernelTrimming

/-! # Compatibility of the shared sampler with the actual trim map -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem lastMode_commonTaylorSampling_eq (D : AdaptedInfraredCutoffData)
    (j r : ℕ) (z y : ℤ × ℤ) :
    @jetTaylorSampling lastMode_commonF54SamplingKernel D.shell j r z y =
      @jetTaylorSampling (jetF54SamplingKernel D) D.shell j r z y := by
  unfold jetTaylorSampling
  rw [(lastMode_commonF54SamplingKernel_eq_on_chart D j).1]

/-- The trim applied by the shared calculus to a matched chart is the
same Taylor-remainder map as in the chartwise flow. Both the
quadratic and quartic restored coefficients use the same sampled
kernel (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem lastMode_commonF54Trim_eq_on_chart {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (D : AdaptedInfraredCutoffData) (j : ℕ) :
    @JetKernel.trim lastMode_commonF54SamplingKernel p K D.shell j =
      @JetKernel.trim (jetF54SamplingKernel D) p K D.shell j := by
  unfold JetKernel.trim
  congr 2
  funext n a x
  rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
  · simp only [JetKernel.quadraticTrimCoefficient, lastMode_commonTaylorSampling_eq]
  · simp only [JetKernel.quarticTrimCoefficient, lastMode_commonTaylorSampling_eq]

end TiltedIsing.Impl.Transfer
