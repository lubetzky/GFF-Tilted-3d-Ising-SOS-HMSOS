-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledInputBudget
public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Input chart estimates for the matched bulk history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped ENNReal

/-- The half-scale mass convention decreases the bound for the
dimensionless constant coefficient on transport to the outer chart.
The quartic and slopes keep their units (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem LastModeMatchedDispersion.outerHistory_magnitude_le_of_flowBounds
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (M.bulk.flow.history.q j) +
      |M.bulk.flow.history.lambda (j + 1) - M.bulk.flow.history.lambda j| +
      |M.bulk.flow.history.lambda j - M.bulk.flow.lambdaLimit| ≤
        B * δ * (((2 : ℝ) ^ (-r)) ^ j))
    (hlim : |M.bulk.flow.lambdaLimit| ≤ B * δ)
    (ζ : ℕ → ℂ) (j : ℕ) :
    let H := criticalOuterHistory (sourceCriticalPrescribedHistory M.bulk.flow.history ζ)
    ((H.localCoefficients j).magnitude : ℝ) ≤ 2 * B * δ := by
  intro H
  let q := M.bulk.flow.history.q j
  let l := M.bulk.flow.history.lambda j
  let quarticLimit := M.bulk.flow.lambdaLimit
  have hδ : 0 ≤ δ := M.decay_eq ▸ M.bulk.dBeta_pos.le
  have hrate := Real.rpow_le_one_of_one_le_of_nonpos
    (show (1 : ℝ) ≤ 2 by norm_num) (neg_nonpos.mpr hr)
  have hflow' : criticalFlowQuadraticCoefficientNorm q +
      |M.bulk.flow.history.lambda (j + 1) - l| + |l - quarticLimit| ≤ B * δ :=
    (hflow j).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (Real.rpow_nonneg (by norm_num) _) hrate (n := j)) (mul_nonneg hB hδ))
  have hquad₀ : 0 ≤ criticalFlowQuadraticCoefficientNorm q :=
    (norm_nonneg q.1).trans (le_max_left _ _)
  have hquad : criticalFlowQuadraticCoefficientNorm q ≤ B * δ := by
    linarith only [hflow', abs_nonneg (M.bulk.flow.history.lambda (j + 1) - l), abs_nonneg (l - quarticLimit)]
  have hquart : |l| ≤ 2 * B * δ := by
    have htriangle := abs_add_le (l - quarticLimit) quarticLimit
    rw [sub_add_cancel] at htriangle
    linarith only [hflow', hquad₀, hlim, htriangle,
      abs_nonneg (M.bulk.flow.history.lambda (j + 1) - l)]
  let b : NNReal := ⟨2 * B * δ, by positivity⟩
  change (↑((H.localCoefficients j).magnitude) : ℝ) ≤ (b : ℝ)
  rw [NNReal.coe_le_coe, JetLocalCoefficients.magnitude, max_le_iff, max_le_iff]
  refine ⟨⟨Finset.sup_le fun v _ => ?_, Finset.sup_le fun va _ => ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe]
    change ‖q.1 v / 2‖ ≤ 2 * B * δ
    have hν := (norm_le_pi_norm q.1 v).trans
      ((le_max_left ‖q.1‖ ‖q.2‖).trans hquad)
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num [Complex.norm_natCast]]
    linarith only [hν, mul_nonneg hB hδ]
  · rw [← NNReal.coe_le_coe]
    change ‖q.2 va‖ ≤ 2 * B * δ
    have hv := (norm_le_pi_norm q.2 va).trans
      ((le_max_right ‖q.1‖ ‖q.2‖).trans hquad)
    linarith only [hv, mul_nonneg hB hδ]
  · rw [← NNReal.coe_le_coe]
    change ‖(l : ℂ)‖ ≤ 2 * B * δ
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hquart

set_option backward.isDefEq.respectTransparency false in
/-- The sampled estimate on the matched compensated endpoint and its
prescribed shells. The matched bulk flow bounds supply the local part
of each input, including the terminal local part. The identity for
the prescribed history is the outer-chart clause of the causal
matched flow (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.sampledInputBudget_of_theoremOne
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (C : JetFlowConstants)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1)
    (J : ℕ) (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hδ₁ : δ ≤ 1)
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (M.bulk.flow.history.q j) +
      |M.bulk.flow.history.lambda (j + 1) - M.bulk.flow.history.lambda j| +
      |M.bulk.flow.history.lambda j - M.bulk.flow.lambdaLimit| ≤
        B * δ * (((2 : ℝ) ^ (-r)) ^ j))
    (hlim : |M.bulk.flow.lambdaLimit| ≤ B * δ) (ζ : ℕ → ℂ)
    (hH : M.bulk.prescribedHistory =
      criticalOuterHistory (sourceCriticalPrescribedHistory M.bulk.flow.history ζ)) :
    let D := M.infrared
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g j := sourceRGShellPairing D (M.bulk.normalizedShells j)
    let G := sourceRGIntegration D M.bulk.normalizedShells
    let s j := infraredScale D.shell j
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let H := M.bulk.prescribedHistory
    let V := M.bulk.initialInteraction
    let Vj j := G.flowInput D.shell H V j
    let K := 3 * C.cS + C.C₁ * (C.CLoc * (2 * B)) ^ 2 + C.CLoc * (2 * B)
    JetFlowTheorem1StatementWithSampling C g D.shell H V J (2 * B * δ) δ →
    ∀ j ≤ J + 1, ∀ (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ), κ ≤ C.κ → ρ ≤ C.ρ →
      (Vj j).normAt κ ρ (s j) ≤ ENNReal.ofReal (K * δ) ∧
      ∃ hfin : (Vj j).FiniteAt κ ρ (s j),
        ‖(Vj j).periodizedChart Γ phase hphase κ ρ (s j) hκ hρ (hs j) hfin‖ ≤ K * δ := by
  intro D g G s hs H V Vj K htheorem
  have hδ : 0 ≤ δ := M.decay_eq ▸ M.bulk.dBeta_pos.le
  refine lastMode_sampledIncomingChart_le_of_theoremOne C D g H V Γ phase hphase J
    δ (2 * B) hδ hδ₁ (by positivity) htheorem ?_
  intro j _
  rw [show H = M.bulk.prescribedHistory from rfl, hH]
  simpa only using M.outerHistory_magnitude_le_of_flowBounds B r hB hr hflow hlim ζ j

end TiltedIsing.Impl.Transfer
