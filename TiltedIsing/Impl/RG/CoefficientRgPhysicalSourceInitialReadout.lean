-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialDiscKernel
import Mathlib.Tactic

/-! # Initial local coefficient of the physical one-edge source -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The actual scale-zero local coefficient of a unit source on one edge
is bounded by the first-step marked norm (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). The estimate is uniform over the edge
and Fermi points. Its constant uses only the source radius and the
field-weight parameter of the marked norm. -/
theorem coefficientRgPhysicalSourceReadout_zero_of_markedNorm
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (e : CoefficientRgEdge) :
    ‖coefficientRgPhysicalSourceReadout D O
      (coefficientRgFirstStepSourceField (F := {e}) w D.shell.p) (fun _ => 1) 0‖ ≤
      (8 / c.val ^ 2) * (2 / (ρ : ℝ)) * (firstBulkSourceMarkedNorm w a c ρ).toReal := by
  let b : {x : ℝ // 0 < x} := ⟨a.val / 2, half_pos a.property⟩
  have hmargin : b.val + a.val / 2 ≤ a.val := by dsimp [b]; linarith
  obtain ⟨P, hP₀, hP, hmass⟩ :=
    coefficientRgFirstStepSourceField_singleEdgeDiscSlots_of_markedNorm
      w a b c ρ hρ h (half_pos a.property) hmargin
      (κ := 0) (s := 1) le_rfl zero_lt_one (by simpa only [zero_mul] using b.property.le)
      D.shell.p e 2
  have hρ' : 0 < (ρ : ℝ) := hρ
  have h0 : (0 : ℂ) ∈ Metric.ball 0 ((ρ : ℝ) / 2) :=
    Metric.mem_ball_self (half_pos hρ')
  let B := ENNReal.ofReal (1 / c.val ^ 2) *
    ((8 : ℝ≥0∞) * (ENNReal.ofReal (2 / (ρ : ℝ)) * firstBulkSourceMarkedNorm w a c ρ))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ne))
  have hmass' (α : Fin 2 → Fin 4) : (∑' x, ENNReal.ofReal (P α x)) ≤ B := by
    refine (ENNReal.le_tsum (f := fun α => ∑' x, ENNReal.ofReal (P α x)) α).trans ?_
    convert hmass using 1
    dsimp only [B]
    norm_num
  let f (α : Fin 2 → Fin 4) (x : Fin 2 → ℤ × ℤ) :=
    deriv (fun z => coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
      (fun _ => z) 2 (fun i => (α i, JetMultiIndex.zero)) x) 0
  have hle (α) (x) : ‖f α x‖ ≤ P α x := by
    simpa [f, sourceAnchoredAreaWeight, jetPositionWeight] using (hP α x 0 h0).1
  have hsum (α) : ‖∑' x, f α x‖ ≤ B.toReal := by
    have hne := ne_top_of_le_ne_top hB (hmass' α)
    have hs : Summable (P α) := by
      simpa only [ENNReal.toReal_ofReal (hP₀ α _)] using ENNReal.summable_toReal hne
    have hf := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (hle α)
    have hh := ENNReal.toReal_mono hB (hmass' α)
    rw [← ENNReal.ofReal_tsum_of_nonneg (hP₀ α) hs,
      ENNReal.toReal_ofReal (tsum_nonneg (hP₀ α))] at hh
    exact (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum (hle α) hs).trans hh)
  have hu (z : ℂ) :
      z • (fun _ : {f // f ∈ ({e} : Finset CoefficientRgEdge)} => (1 : ℂ)) =
        fun _ => z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hconst : B.toReal =
      (8 / c.val ^ 2) * (2 / (ρ : ℝ)) * (firstBulkSourceMarkedNorm w a c ρ).toReal := by
    dsimp only [B]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    norm_num; ring
  rw [← hconst]
  apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2
  intro ω
  apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2
  intro ω'
  let α : Fin 2 → Fin 4 := ![jetBlackLabel ω, jetWhiteLabel ω']
  have hα : (fun i => (α i, JetMultiIndex.zero)) =
      ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω', JetMultiIndex.zero)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [coefficientRgPhysicalSourceReadout, sourceRGRawBilinearReadout,
    sourceRGRawOneSource, sourceRGSourceFieldDifference, hu, f, hα] using hsum α

end TiltedIsing.Impl.RG
