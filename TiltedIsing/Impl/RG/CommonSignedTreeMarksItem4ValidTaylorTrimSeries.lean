-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import TiltedIsing.Impl.RG.JetKernelTrimBound
import Mathlib.Tactic

/-! # Commutation of the Taylor trim with signed sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- A fixed Taylor trim commutes with the signed sum. The stronger spatial
weight bounds the sum of individual trimmed masses at the very same scale. -/
theorem KernelChart.taylorRem_sum_of_mass_of_valid (D : KernelChart)
    (hT : D.loc = .taylor) (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1)) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C ≥ (1 : ℝ),
      ∀ (j : ℕ) (b : ℝ), 0 < b → ∀ (r : KernelRoots D.p),
        let s := infraredScale D.shell (j + 1)
        let θ := Real.sqrt 2 * κ
        (∑' i, (r.term i).normAt θ b s) < ⊤ →
        JetKernel.tsum (r.map (D.rem (j + 1))).term = D.rem (j + 1) (JetKernel.tsum r.term) ∧
          (∀ K : JetKernel D.p, (D.rem (j + 1) K).normAt κ b s ≤
            ENNReal.ofReal C * K.normAt θ b s) ∧
          (∑' i, ((r.map (D.rem (j + 1))).term i).normAt κ b s) ≤
            ENNReal.ofReal C * (∑' i, (r.term i).normAt θ b s) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨cS, κ₀, hcS, hκ₀, trim⟩ := JetKernel.trim_normAt_le
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκle
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := trim κ hκ hκle
  let C := 6 * cS * max M₁ M₂
  have hM : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hcS) (sub_nonneg.mpr hM)]
  refine ⟨C, hC, ?_⟩
  intro j b hb r s θ hr
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hθ : 0 < θ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  have rem (K : JetKernel D.p) : D.rem (j + 1) K = K.trim D.shell (j + 1) := by
    unfold KernelChart.rem
    rw [hT]
  have hm (K : JetKernel D.p) :
      (D.rem (j + 1) K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s := by
    rw [rem]
    have ht := htrim D.shell j (hValid j) b D.p K
    rw [K.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ D.shell j] at ht
    exact ht
  refine ⟨?_, hm, ?_⟩
  · change JetKernel.tsum (fun i => D.rem (j + 1) (r.term i)) = _
    rw [show (fun i => D.rem (j + 1) (r.term i)) =
      (fun i => (r.term i).trim D.shell (j + 1)) from funext fun i => rem (r.term i)]
    rw [rem]
    exact (JetKernel.trim_tsum_of_sum_normAt_lt_top r.term θ b s hθ hb hs hr
      D.shell (j + 1) (hValid j)).symm
  · change (∑' i, (D.rem (j + 1) (r.term i)).normAt κ b s) ≤ _
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => hm (r.term i)

end TiltedIsing.Impl.RG.Packet3
