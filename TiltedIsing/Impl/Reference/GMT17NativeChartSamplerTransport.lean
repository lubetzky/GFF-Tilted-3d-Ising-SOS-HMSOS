-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartAdapter
public import TiltedIsing.Impl.RG.JetKernelFullSubtraction
public import TiltedIsing.Impl.RG.JetKernelCircularPlateauSampling
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import Mathlib.Tactic

/-! # Overlap of the cell sampling plateau and the plateau

Both trimmings represent the same Taylor subtraction wherever their
plateaus overlap and the quadratic Fermi sectors are separated.
This gives the low-form part of sampler transport. A spatial bound
for the cell trim uses its own sampling kernel.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The native sampling radius is exactly dyadic from the first slow
shell. The ratio to the engineering scale can depend on the chart. -/
theorem chartCellSamplingRadius_eq_scale (D : InfraredShellData) (k : ℕ) (hk : 1 ≤ k) :
    chartCellSamplingRadius D k =
      max 2 (Real.sqrt 2 * (2 * Real.pi / 3) / D.dStar.val) * infraredScale D k := by
  have hs : 0 ≤ infraredScale D k := (div_pos D.dStar.property (by positivity)).le
  rw [chartCellSamplingRadius, max_eq_left hk, max_mul_of_nonneg _ _ hs]
  congr 1
  unfold infraredScale
  field_simp [D.dStar.property.ne']

/-- Over the common plateau, changing to the actual native
sampler preserves the representative of the same finite input. -/
theorem chartCellSampler_trim_lowEquivalent_f54_of_finiteAt
    (A : AdaptedInfraredCutoffData) (k : ℕ) (W : RenormalizedQuasiparticleInteraction)
    {K : JetKernel W.fermiPoint} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hF : (jetF54SamplingKernel A).Valid A.shell k)
    (hcell : W.radius ≤ chartCellSampler.plateau A.shell k)
    (hf54 : W.radius ≤ (jetF54SamplingKernel A).plateau A.shell k)
    (hπ : W.radius < Real.pi) :
    (@JetKernel.trim chartCellSampler _ K A.shell k).LowEquivalent W.radius
      (@JetKernel.trim (jetF54SamplingKernel A) _ K A.shell k) := by
  have hc := @JetKernel.FiniteAt.trim_subtraction_lowEquivalent chartCellSampler W K
    κ ρ s hK hκ hρ hs A.shell k (chartCellSampler_valid A.shell k) hcell hπ
  have hf := @JetKernel.FiniteAt.trim_subtraction_lowEquivalent (jetF54SamplingKernel A) W K
    κ ρ s hK hκ hρ hs A.shell k hF hf54 hπ
  exact hc.trans hf.symm

/-- The actual cell trim has a uniform weighted bound at the
outgoing scale, paid by the stronger incoming spatial weight. -/
theorem chartCellSampler_trim_normAt_le :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j : ℕ) (ρ : ℝ)
        (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
        let s := infraredScale D (j + 1)
        (@JetKernel.trim chartCellSampler _ K D (j + 1)).normAt κ ρ s ≤
          ENNReal.ofReal C * K.normAt (Real.sqrt 2 * κ) ρ s := by
  letI sampler : JetSamplingKernel := chartCellSampler
  obtain ⟨cS, c, hcS, hc, hbound⟩ := JetKernel.trim_normAt_le
  refine ⟨c, hc, fun κ hκ hk => ?_⟩
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := hbound κ hκ hk
  have hC : 0 < 6 * cS * max M₁ M₂ :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hcS))
      ((zero_lt_one.trans_le hM₁).trans_le (le_max_left _ _))
  refine ⟨_, hC, fun D j ρ p K => ?_⟩
  have hh := htrim D j (chartCellSampler_valid D (j + 1)) ρ p K
  rw [K.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ D j] at hh
  exact hh

end TiltedIsing.Impl.Reference.GMT17Native
