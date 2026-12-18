-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksSineTrimDerivative
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import Mathlib.Tactic

/-! # Sine remainder as a bounded linear map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The sine remainder first subtracts the literal embedded local
readout and then applies the same fixed sampler as the Taylor chart. -/
theorem KernelChart.sineRem_exists_clm_of_valid
    (D : KernelChart) (hD : D.loc = .sine) (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 1 ≤ b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cS, cap, hcS, hcap, htrim⟩ := JetKernel.trim_normAt_le
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb s hs Q P
  have hθ : 0 < Q.κ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := htrim κ hκ hκcap
  have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 1) := hValid j
  let C := 6 * cS * max M₁ M₂
  have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans (hM₁.trans (le_max_left _ _)))
  have hbnd (V : JetKernel D.p) : (V.trim D.shell (j + 1)).normAt P.κ P.ρ P.s ≤
      ENNReal.ofReal C * V.normAt Q.κ Q.ρ Q.s := by
    have h := htrim D.shell j hvalid b D.p V
    rw [V.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ D.shell j] at h
    exact h
  obtain ⟨T, hT⟩ := jetFixedTrim_exists_clm_of_normBound P Q hθ D.shell (j + 1) hvalid C hC hbnd
  obtain ⟨_, R, _, hR, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q hθ hb
  obtain ⟨E, hE⟩ := sineEmbed_exists_clm D hD (j + 1) Q.κ b (zero_lt_one.trans_le hb)
  let U : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q :=
    ContinuousLinearMap.id ℂ _ - E.comp R
  have he (V : JetKernelTreeFullSpace D.p Q) : (E (R V)).val = D.embed (j + 1) (V.val.localReadout s) := by
    rw [hE, hR]
    rfl
  refine ⟨T.comp U, fun V => ?_⟩
  change (T (U V)).val = _
  rw [hT]
  have hu : (U V).val = V.val.add (((E (R V)).val).smul (-1)) := rfl
  rw [hu, he]
  unfold KernelChart.rem
  rw [hD]

end TiltedIsing.Impl.RG.Packet3
