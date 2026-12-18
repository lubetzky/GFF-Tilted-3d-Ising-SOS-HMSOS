-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # A norm bound for the initial Taylor remainder -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Bound raw Taylor subtraction with the actual low-jet readout. The
constant is uniform in the scale and degree reserve, at fixed spatial
weight (§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGRemainder_normAt_le_of_normAt
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (ρ s x : ℝ),
      1 ≤ ρ → 0 < s → 0 ≤ x → K.normAt κ ρ s ≤ ENNReal.ofReal x →
      (sourceRGRemainder s K).normAt κ ρ s ≤
        ENNReal.ofReal ((1 + (6 * ρ ^ 2 + ρ ^ 4) * (C * ρ⁻¹ ^ 2)) * x) := by
  obtain ⟨C, hC, hread⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨C, hC, ?_⟩
  intro p K ρ s x hρ hs hx hK
  let B := C * ρ⁻¹ ^ 2
  let L := 6 * ρ ^ 2 + ρ ^ 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have h := (hread p K ρ s hρ hs (hK.trans_lt ENNReal.ofReal_lt_top)).trans
      (mul_le_mul le_rfl hK bot_le bot_le)
  rw [← ENNReal.ofReal_mul hB] at h
  have hm : ((K.localReadout s).magnitude : ℝ) ≤ B * x :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hx)).mp h
  have hloc : (JetKernel.localize p s (K.localReadout s)).normAt κ ρ s ≤
      ENNReal.ofReal (L * (B * x)) :=
    (JetKernel.localize_normAt_le p κ ρ s hs _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm hL))
  unfold sourceRGRemainder
  apply (JetKernel.add_normAt_le _ _ κ ρ s hs.le).trans
  rw [JetKernel.smul_normAt, norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
  apply (add_le_add hK hloc).trans_eq
  rw [← ENNReal.ofReal_add hx (mul_nonneg hL (mul_nonneg hB hx))]
  congr 1
  dsimp only [B, L]
  ring

end TiltedIsing.Impl.RG
