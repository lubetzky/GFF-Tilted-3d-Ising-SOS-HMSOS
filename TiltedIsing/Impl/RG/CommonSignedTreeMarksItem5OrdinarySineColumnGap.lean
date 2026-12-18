-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryQuadraticColumnGap

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryQuadraticColumnGap
import TiltedIsing.Impl.RG.JetKernelSlopeReadoutBound
import Mathlib.Tactic

/-! # The fixed sine remainder of a quadratic column -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Bound each signed sine correction before adding the magnitudes of
different sampler columns. The slope readout uses the fixed reference
norm, and the sampled sine slope pays the scale gap. -/
theorem KernelChart.sineCorrection_quadratic_joinedNormAt_gap_le_of_support
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ s b : ℝ, 0 < s → 1 ≤ b →
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        D.sampler.Valid D.shell k → infraredScale D.shell k ≤ s / 2 →
        ∀ K : JetKernel D.p, K.FiniteAt κ b s →
          K.FiniteAt κ b (infraredScale D.shell k) →
          K.retainIrrelevant = JetKernel.zero D.p →
          (∀ n, n ≠ 2 → ∀ a x, K.value n a x = 0) →
          wickJoinedNormAt (D.rem k K) κ b (infraredScale D.shell k) ≤
            ENNReal.ofReal (C * (infraredScale D.shell k / s)) * K.normAt κ b s := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨c, hc, hquad⟩ := quadraticTrim_normAt_gap_le_of_support
  obtain ⟨c', hc', hsine⟩ := sineSlope_trim_finSum_joinedNormAt_gap_le
  refine ⟨min c c', lt_min hc hc', fun κ hκ hcap s b hs hb => ?_⟩
  obtain ⟨A, hA, hquad⟩ := hquad κ hκ (hcap.trans (min_le_left _ _))
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨L, hL, hsine⟩ := hsine κ hκ (hcap.trans (min_le_right _ _)) D.p s b hs hb'
  obtain ⟨B, hB, hSlopes⟩ := jetLocalReadout_slope_bound κ hκ
  refine ⟨A + L * (4 * (B / b ^ 2)), by positivity, ?_⟩
  intro k hv hgap K hKs hKt hir hdegree
  let t := infraredScale D.shell k
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hread (wa : Fin 2 × Fin 2) :
      ‖(K.localReadout t).slope wa.1 wa.2‖ ≤ (B / b ^ 2) * (K.normAt κ b s).toReal := by
    have h := hSlopes D.p K b s hKs hb' hs wa.1 wa.2
    change b ^ 2 * ‖(K.localReadout t).slope wa.1 wa.2‖ ≤ _ at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h)
  have hsum : (∑ wa : Fin 2 × Fin 2, ‖(K.localReadout t).slope wa.1 wa.2‖) ≤
      (4 * (B / b ^ 2)) * (K.normAt κ b s).toReal := by
    calc
      _ ≤ ∑ _wa : Fin 2 × Fin 2, (B / b ^ 2) * (K.normAt κ b s).toReal :=
        Finset.sum_le_sum fun wa _ => hread wa
      _ = _ := by simp [mul_assoc]
  have hq : wickJoinedNormAt (K.trim D.shell k) κ b t ≤
      ENNReal.ofReal (A * (t / s)) * K.normAt κ b s := by
    apply (wickJoinedNormAt_le_normAt_of_degree_le_four _ κ b t ht.le ?_).trans
      (hquad D.shell k hv s hs hgap D.p K hir hdegree b)
    intro n hn a x
    rw [K.trim_value_of_degree_ne D.shell k n (by omega) (by omega), hdegree n (by omega)]
  let S := JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
      (sineSlope D.p wa.1 wa.2).smul ((K.localReadout t).slope wa.1 wa.2))
  have hS : wickJoinedNormAt (S.trim D.shell k) κ b t ≤
      ENNReal.ofReal ((L * (4 * (B / b ^ 2))) * (t / s)) * K.normAt κ b s := by
    refine (hsine D.shell k hv hgap (K.localReadout t).slope).trans ?_
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_
    change ENNReal.ofReal (L * (t / s) * ((4 * (B / b ^ 2)) * (K.normAt κ b s).toReal)) = _
    rw [show L * (t / s) * ((4 * (B / b ^ 2)) * (K.normAt κ b s).toReal) =
      ((L * (4 * (B / b ^ 2))) * (t / s)) * (K.normAt κ b s).toReal by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKs.ne]
  rw [D.sineRem_eq_trim_sub_sineSlopes hD k K hκ hb hKt hv]
  change wickJoinedNormAt ((K.trim D.shell k).add ((S.trim D.shell k).smul (-1))) κ b t ≤ _
  refine (wickJoinedNormAt_add_le _ _ κ b t).trans ?_
  rw [wickJoinedNormAt_neg, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  exact add_le_add hq hS

end TiltedIsing.Impl.RG.Packet3
