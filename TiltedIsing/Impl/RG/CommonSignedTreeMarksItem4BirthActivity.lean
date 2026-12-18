-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorFirst
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # The fixed-trim and local-readout mass of a birth family -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- A joined pretrim bound controls the specified dimensionless output
activity, with the same fixed operator on every address. -/
theorem KernelChart.item4_outputActivity_sum_le_of_joinedPretrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ), 0 ≤ m →
          let s := infraredScale D.shell j
          (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
          (∑' i, D.item4OutputActivity j κ b (K i)) ≤ ENNReal.ofReal (C * m) := by
  cases hD : D.loc
  all_goals
    obtain ⟨cap, hcap, ht⟩ :=
      (by first | exact D.markedFamilies_readout_and_taylorRem_of_pretrim hD
                | exact D.markedFamilies_readout_and_sineRem_of_pretrim hD :
      ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
        ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
          @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
          ∀ {I : Type} (K : I → JetKernel D.p) (m : ℝ),
            let s := infraredScale D.shell j
            let t := infraredScale D.shell (j + 1)
            (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m →
            (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal m ∧
            (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤ ENNReal.ofReal (C * m) ∧
            (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal (C * m))
    refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
    obtain ⟨C, hC, htrim⟩ := ht κ hκ hk
    refine ⟨2 * C, by positivity, ?_⟩
    intro b hb j hv I K m hm s hmass
    obtain ⟨_, hRead, hTrim⟩ := htrim b hb j hv K m hmass
    simp only [KernelChart.item4OutputActivity, ENNReal.tsum_add]
    refine (add_le_add hTrim hRead).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hC.le hm) (mul_nonneg hC.le hm)]
    congr 1
    ring

/-- Uniformly bound the dimensionless readout at the observation shell
when the two absolute masses there are finite. -/
theorem KernelChart.item4_outputActivity_sum_le_of_raw_and_trim
    (D : KernelChart) (κ : ℝ) (hκ : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : ℝ, 1 ≤ b → ∀ {I : Type} (j : ℕ) (K : I → JetKernel D.p)
      (a m : ℝ), 0 ≤ a → 0 ≤ m →
      let t := infraredScale D.shell (j + 1)
      (∑' i, (K i).normAt κ b t) ≤ ENNReal.ofReal a →
      (∑' i, wickJoinedNormAt (D.rem (j + 1) (K i)) κ b t) ≤ ENNReal.ofReal m →
      (∑' i, D.item4OutputActivity j κ b (K i)) ≤ ENNReal.ofReal (m + L * (b⁻¹ ^ 2) * a) := by
  obtain ⟨L, hL, hRead⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨L, hL, ?_⟩
  intro b hb I j K a m ha hm t hA hM
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc : 0 ≤ L * b⁻¹ ^ 2 := mul_nonneg hL.le (sq_nonneg _)
  have h (i : I) :
      ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖ ≤
        ENNReal.ofReal (L * b⁻¹ ^ 2) * (K i).normAt κ b t :=
    (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le _)).trans
      (hRead D.p (K i) b t hb ht ((ENNReal.le_tsum i).trans_lt (hA.trans_lt ENNReal.ofReal_lt_top)))
  have hA' : (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout t)‖) ≤
      ENNReal.ofReal (L * b⁻¹ ^ 2 * a) := (ENNReal.tsum_le_tsum h).trans (by
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hc]
    exact mul_le_mul_right hA _)
  simp only [KernelChart.item4OutputActivity, ENNReal.tsum_add]
  exact (add_le_add hM hA').trans_eq (ENNReal.ofReal_add hm (mul_nonneg hc ha)).symm

end TiltedIsing.Impl.RG.Packet3
