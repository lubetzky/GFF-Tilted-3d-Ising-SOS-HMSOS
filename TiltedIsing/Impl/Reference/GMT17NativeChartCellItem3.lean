-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
import Mathlib.Tactic

/-! # The checkerboard-sampler instance, item 3 -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The sampler-specific item 3 still to prove for the calibrated chart.
The actual checkerboard bare interaction is admitted at the strengthened
spatial weight by `chartPhysicalBare_admitted`. The
seven conclusions are those of `KernelChart.item3At`, evaluated with
the actual cell trim. Constants can depend on the engineering shell
datum and the given line and Gram constants. The top line control is
explicit. At positive depth the folded multiplier provides its own
sine displacement control on the half-disc. -/
def ChartCellItem3 (D : InfraredShellData) (κ₀ c₁ cΓ : ℝ) : Prop :=
  let C := chartTwoStartUnitCandidate D
  ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ K : ℝ),
    κ.val ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧ 0 < K ∧
    ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = C.p)
      (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
      conditionalRGInfraredEndpointNorm ε D.dStar
        ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩ W.kernel ≤
        ENNReal.ofReal δ →
    ∀ (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ), (h 0).2 = 0 →
      JetKernelTreeShellControl (C.pair (j := 0) (fun i => h i.val))
        (Real.sqrt 2 * κ.val) (infraredScale D 0) c₁ cΓ →
      (∀ j ≤ J, 1 ≤ j →
        (∀ ω, ‖(h j).1.1 ω‖ ≤ ε.val) ∧ (∀ ω k, ‖(h j).1.2.1 ω k‖ ≤ ε.val) ∧
          ‖(h j).1.2.2‖ ≤ ε.val ∧ ‖(h j).2‖ ≤ ε.val) →
      ∀ j ≤ J, C.item3At W hp h κ.val b ε.val δ K j

/-- The chart's own trim has the weighted sampling estimate and the
plateau is valid at every outgoing scale. -/
theorem chartCellItem3_sampler_bounds (D : InfraredShellData) :
    (∀ k, (chartTwoStartUnitCandidate D).sampler.Valid D k) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (b : ℝ) (K : JetKernel chartCellFermi),
        let s := infraredScale D (j + 1)
        (@JetKernel.trim (chartTwoStartUnitCandidate D).sampler _ K D (j + 1)).normAt κ b s ≤
          ENNReal.ofReal C * K.normAt (Real.sqrt 2 * κ) b s := by
  refine ⟨chartCellSampler_valid D, ?_⟩
  obtain ⟨c, hc, h⟩ := chartCellSampler_trim_normAt_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, htrim⟩ := h κ hκ hκc
  exact ⟨C, hC, fun j b K => htrim D j b chartCellFermi K⟩

end TiltedIsing.Impl.Reference.GMT17Native
