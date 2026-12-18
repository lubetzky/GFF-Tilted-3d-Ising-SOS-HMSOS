-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # Comparing the endpoint weights and the initial matching readouts -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- An endpoint bound with a stronger spatial weight and a smaller degree
parameter also serves the residual calculus at the same outer scale. -/
theorem conditionalRGInfraredEndpointNorm_le_of_tuningWeights
    {ε ε' : ConditionalRGDegreeParameter} {s κ κ' : {u : ℝ // 0 < u}}
    (hε : ε'.val ≤ ε.val) (hκ : κ.val ≤ κ'.val) (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε s κ W ≤ conditionalRGInfraredEndpointNorm ε' s κ' W := by
  simpa only [one_mul] using conditionalRGInfraredEndpointNorm_le_of_termwise ε ε' s s κ κ' W 1
    (fun n _ α x => by
      rw [one_mul]
      apply mul_le_mul' <;> apply ENNReal.ofReal_le_ofReal
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg s.property.le _)
        exact Real.rpow_le_rpow_of_nonpos ε'.property.1 hε (neg_nonpos.mpr (Nat.cast_nonneg n))
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by norm_num))
          (conditionalRGPositionTreeLength_nonneg _ x))

/-- At each fixed outer scale the same endpoint norm bounds the first two
matching coordinates and the half-chart initial quartic. A single real
factor works for the entire moving-weight chart (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgSampledTuningReadout_le_of_normAt
    {S : JetSamplingKernel} (C : JetFlowConstants) (hC : @JetFlowCalculusBounds S C)
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hNorm : U.normAt C.κ C.ρ s ≤ ENNReal.ofReal δ) :
    let B := 2 * (C.CL * C.ρ⁻¹ ^ 2)
    (s⁻¹ * ‖U.symbol 1 (jetQuadraticLabels 0) 0‖ +
      ‖((U.localReadout s).slope 0 0, (U.localReadout s).slope 0 1)‖ ≤ B * δ) ∧
    |(U.localReadout (s / 2)).quartic.re| ≤ B * δ := by
  intro B
  let L := C.CL * C.ρ⁻¹ ^ 2
  let r := U.localReadout s
  have hL : 0 ≤ L := by dsimp [L]; positivity [C.CL_pos]
  have hFin : U.FiniteAt C.κ C.ρ s := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hRead : (r.magnitude : ℝ) ≤ L * δ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hδ)).mp
    have h := (@JetFlowCalculusBounds.readout_bound S C hC p U s hs hFin).trans
      (mul_le_mul_right hNorm (ENNReal.ofReal L))
    rwa [← ENNReal.ofReal_mul hL] at h
  have hMass : ‖r.nu 0‖ ≤ (r.magnitude : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := fun w : Fin 2 => ‖r.nu w‖₊) (Finset.mem_univ 0)).trans
      ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ r.magnitude)
  have hSlope (a : Fin 2) : ‖r.slope 0 a‖ ≤ (r.magnitude : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := fun w : Fin 2 × Fin 2 => ‖r.slope w.1 w.2‖₊)
      (Finset.mem_univ (0, a))).trans ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ r.magnitude)
  have hQuartic : ‖r.quartic‖ ≤ (r.magnitude : ℝ) := by
    exact_mod_cast (le_max_right _ _ : ‖r.quartic‖₊ ≤ r.magnitude)
  constructor
  · have hν : s⁻¹ * ‖U.symbol 1 (jetQuadraticLabels 0) 0‖ = ‖r.nu 0‖ := by
      change _ = ‖U.symbol 1 (jetQuadraticLabels 0) 0 / (s : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_eq_mul_inv, mul_comm]
    rw [hν]
    change ‖r.nu 0‖ + max ‖r.slope 0 0‖ ‖r.slope 0 1‖ ≤ _
    dsimp [B]
    linarith [add_le_add hMass (max_le (hSlope 0) (hSlope 1))]
  · change |r.quartic.re| ≤ _
    exact ((Complex.abs_re_le_norm _).trans (hQuartic.trans hRead)).trans (by
      dsimp [B]; nlinarith only [mul_nonneg hL hδ])

end TiltedIsing.Impl.RG
