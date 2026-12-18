-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
public import TiltedIsing.Impl.RG.JetKernelSymbol
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates

/-! # Integrated mass of the two orientations of an actual selected line -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- A line in the rescaled Gram units, with its selected spatial weight.
The endpoint types retain both the flavour and the derivative label. -/
@[expose] noncomputable def uvPlaneSelectedLine {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (κ s : ℝ) (b w : JetLeg × (ℤ × ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖g.value b w‖ * jetKernelOneStepLineWeight κ s (b.2 - w.2))

/-- At either fixed endpoint of the weighted line, the sum over the
other endpoint costs the integrated spatial estimate times the finite
number of actual jet labels. -/
theorem uvPlaneSelectedLine_sum_le_of_shellBounds
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds g κ s Ci Cg Cp) (v : JetLeg × (ℤ × ℤ)) :
    (∑' u, uvPlaneSelectedLine g κ s v u) ≤
        (Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci / s) ∧
      (∑' u, uvPlaneSelectedLine g κ s u v) ≤
        (Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci / s) := by
  let W := uvPlaneSelectedLine g κ s
  have hleft (b : JetLeg) : (∑' u : (ℤ × ℤ), W (b,u) v) ≤ ENNReal.ofReal (Ci / s) := by
    have h := (jetKernelOneStep_pair_row_sum g.value g.translate κ s (Ci / s) b v.1
      0 v.2 (G.line b v.1).1 (G.line b v.1).2).1
    simp only [zero_add] at h
    unfold W uvPlaneSelectedLine
    have eh := (ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h.1).symm
    exact eh.trans_le (ENNReal.ofReal_le_ofReal h.2)
  have hright (w : JetLeg) : (∑' u : (ℤ × ℤ), W v (w,u)) ≤ ENNReal.ofReal (Ci / s) := by
    have h := (jetKernelOneStep_pair_row_sum g.value g.translate κ s (Ci / s) v.1 w
      v.2 0 (G.line v.1 w).1 (G.line v.1 w).2).2
    simp only [zero_add] at h
    unfold W uvPlaneSelectedLine
    have eh := (ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) h.1).symm
    exact eh.trans_le (ENNReal.ofReal_le_ofReal h.2)
  constructor
  · change (∑' u, W v u) ≤ _
    rw [ENNReal.tsum_prod', tsum_fintype]
    refine (Finset.sum_le_sum fun i _ => hright i).trans_eq ?_
    simp
  · change (∑' u, W u v) ≤ _
    rw [ENNReal.tsum_prod', tsum_fintype]
    refine (Finset.sum_le_sum fun i _ => hleft i).trans_eq ?_
    simp

end TiltedIsing.Impl.RG.Packet3
