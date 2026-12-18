-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedUVReadoutAbsolute
public import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
import Mathlib.Tactic

/-! # Kernel bounds for the marked UV readout -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The sampler has a uniform weighted lattice-row bound at the
initial shell, on the full range of admissible Steiner exponents. -/
theorem markedUV_f54Sampler_row_bound (G : AdaptedInfraredCutoffData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ κ : ℝ, 0 ≤ κ →
        κ ≤ c * Real.sqrt (infraredScale G.shell 0) / 4 →
        ∀ x : ℝ × ℝ,
          (∑' z : ℤ × ℤ, ENNReal.ofReal
            (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
            ‖(jetF54SamplingKernel G).kernel G.shell 0
              (x - rgIntegerDisplacement z)‖ₑ) ≤
            ENNReal.ofReal ((2 + 48 /
              (c * Real.sqrt (infraredScale G.shell 0) / 2) ^ 4) * C) := by
  letI instF54 : JetSamplingKernel := jetF54SamplingKernel G
  obtain ⟨C, c, hC, hc, hrow⟩ := referencePlanar_samplingKernel_steinerRow_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc x
  exact hrow G.shell 0 (jetF54SamplingKernel_valid G 0) κ hκ hκc x

/-- Continuity of the actual kernel used by the marked source readout. -/
theorem markedUV_f54Kernel_measurable (G : AdaptedInfraredCutoffData) :
    Measurable ((jetF54SamplingKernel G).kernel G.shell 0) :=
  ((jetF54SamplingKernel G).continuous G.shell 0).measurable

/-- The same weighted row estimate gives a pointwise kernel bound, which
ensures integrability against each finite marked variation measure. -/
theorem markedUV_kernel_pointwise_bound_of_row
    (κ : ℝ) (hκ : 0 ≤ κ) (k : ℝ × ℝ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
      ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal A)
    (x : ℝ × ℝ) : ‖k x‖ ≤ A := by
  have hk := markedUV_kernel_norm_le_of_steinerRow κ hκ k (ENNReal.ofReal A)
    ENNReal.ofReal_ne_top hrow x
  simpa only [ENNReal.toReal_ofReal hA] using hk

end TiltedIsing.Impl.Reference.Packet7R1
