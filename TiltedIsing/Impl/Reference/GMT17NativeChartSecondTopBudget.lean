-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondQuarticBudget
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondBareMass
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import TiltedIsing.Impl.RG.JetKernelNormAlgebra
import Mathlib.Tactic

/-! # From the calibrated top step to the actual second input -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem chartHigherDegree_add {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p) :
    chartHigherDegree (K.add L) = (chartHigherDegree K).add (chartHigherDegree L) := by
  apply JetKernel.ext_value
  funext n a x
  simp only [chartHigherDegree, JetKernel.add]
  split_ifs <;> simp

/-- At the top shell the full output is linear in the bare activity.
Its high-degree output is quadratic. The only potentially linear
fast operation is the unary part, whose high-degree input is already
quadratic. Both conclusions concern the actual calibrated chart step. -/
theorem chartCalibratedTop_budgets_of_shellControl (D : InfraredShellData)
    (v : JetFlowLocalVector) {κ b c₁ cΓ : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (P : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (fun _ : Fin 1 => (v, 0))) κ (infraredScale D 0) c₁ cΓ)
    (hres : (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    ∃ r C H : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ H ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      let A := chartTwoStartUnitCandidate D
      let B := A.step (fun _ : Fin 1 => (v, 0)) (chartCellBare a)
      B.normAt κ b (infraredScale D 1) ≤ ENNReal.ofReal (C * |bareCoordinate a|) ∧
      (chartHigherDegree B).normAt κ b (infraredScale D 1) ≤
        ENNReal.ofReal (H * |bareCoordinate a| ^ 2) := by
  let A := chartTwoStartUnitCandidate D
  let h : Hist 0 := fun _ => (v, 0)
  let s := infraredScale D 0
  let G := jetKernelCanonicalIntegration (fun _ => A.pair h)
  let lineRatio := c₁ / cΓ
  let S := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hs : 0 < s := P.scale_pos
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hLineRatio : 0 ≤ lineRatio := div_nonneg P.line_pos.le P.gram_pos.le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  obtain ⟨r, X, Y, hr, hX, hY, H⟩ := chartBare_second_input_budgets κ b s hκ hb hs
  let C := (4 + S) * X
  let C₆ := (2 + S) * Y + 2 * lineRatio * X ^ 2
  let R := min r (1 + lineRatio * X)⁻¹
  have hR : 0 < R := lt_min hr (by positivity)
  refine ⟨R, C, C₆, hR, by dsimp only [C]; positivity, by dsimp only [C₆]; positivity, ?_⟩
  intro a ha A' B
  let η := |bareCoordinate a|
  let K := chartCellBare a
  let F := G.selfPart 0 K
  let Q := G.branchingPart 0 K
  let t := s / 2
  have hη : 0 ≤ η := abs_nonneg _
  have ht : 0 < t := half_pos hs
  have hXR := H a (ha.trans (min_le_left _ _))
  have hsmall : lineRatio * (X * η) ≤ 1 := by
    have hh : η ≤ (1 + lineRatio * X)⁻¹ := ha.trans (min_le_right _ _)
    rw [← one_div, le_div_iff₀ (by positivity)] at hh
    nlinarith only [hh, hη]
  have hB : B = (K.add F).add Q := by
    have hh : A.input h K = K := by
      apply JetKernel.ext_value
      funext n l x
      simp [A, h, KernelChart.input, KernelChart.z, KernelChart.kin, KernelChart.embed,
        chartTwoStartUnitCandidate, chartCellCandidate, JetKernel.normalize, JetKernel.add,
        JetKernel.smul, JetKernel.zero, JetKernel.localize, JetKernel.finSum,
        jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
    change G.integration 0 (A.input h K) = _
    rw [hh]
    rfl
  have hstep (V : JetKernel chartCellFermi) :=
    chartCanonicalFast_normAt_le_of_shellControl P hb₀ hres 0 V
  have hcarry (V : JetKernel chartCellFermi) :
      V.normAt κ b t ≤ 2 * V.normAt κ b s :=
    (V.normAt_half_le_pretrimNorm κ b s hκ.le hs.le).trans
      (V.pretrimNorm_le_twice_normAt κ b s hb₀ hs)
  have hsum (K₁ K₂ K₃ : JetKernel chartCellFermi) :
      ((K₁.add K₂).add K₃).normAt κ b t ≤
        K₁.normAt κ b t + K₂.normAt κ b t + K₃.normAt κ b t :=
    ((K₁.add K₂).add_normAt_le K₃ κ b t ht.le).trans
      (add_le_add (K₁.add_normAt_le K₂ κ b t ht.le) le_rfl)
  have hQ : Q.normAt κ b t ≤ ENNReal.ofReal (2 * lineRatio * (X * η) ^ 2) :=
    (hstep K).2 _ (mul_nonneg hX hη) hXR.1 hsmall
  have hF : F.normAt κ b t ≤ ENNReal.ofReal S * ENNReal.ofReal (X * η) :=
    (hstep K).1.trans (mul_le_mul' le_rfl hXR.1)
  have hFH : (chartHigherDegree F).normAt κ b t ≤
      ENNReal.ofReal S * ENNReal.ofReal (Y * η ^ 2) := by
    have he : chartHigherDegree F = chartHigherDegree (G.selfPart 0 (chartHigherDegree K)) := by
      apply JetKernel.ext_value
      funext n l x
      by_cases hn : 4 < n
      · have hid : chartHigherDegree K = chartHigherDegree (chartHigherDegree K) := by
          apply JetKernel.ext_value
          funext m g y
          simp only [chartHigherDegree]
          split_ifs <;> rfl
        simp only [chartHigherDegree, ite_eq_left hn]
        exact congrFun (congrFun (chartSelfPart_value_eq_of_high_agree _ 0 _ _ hid n (by omega)) l) x
      · simp [chartHigherDegree, hn]
    rw [he]
    exact (chartHigherDegree_normAt_le _ κ b t).trans
      ((hstep (chartHigherDegree K)).1.trans (mul_le_mul' le_rfl hXR.2))
  have htEq : infraredScale D 1 = t := infraredScale_succ D 0
  rw [htEq, hB]
  have hQ₀ : 2 * lineRatio * (X * η) ^ 2 ≤ 2 * (X * η) := by
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hX hη)]
  constructor
  · refine (hsum K F Q).trans ((add_le_add (add_le_add
      ((hcarry K).trans (mul_le_mul' le_rfl hXR.1)) hF)
      (hQ.trans (ENNReal.ofReal_le_ofReal hQ₀))).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hS,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C]
    ring
  · change (chartHigherDegree ((K.add F).add Q)).normAt κ b t ≤ ENNReal.ofReal (C₆ * η ^ 2)
    rw [chartHigherDegree_add (K.add F) Q, chartHigherDegree_add K F]
    refine (hsum _ _ _).trans ((add_le_add (add_le_add
      ((hcarry (chartHigherDegree K)).trans (mul_le_mul' le_rfl hXR.2)) hFH)
      ((chartHigherDegree_normAt_le _ κ b t).trans hQ)).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hS,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C₆]
    ring

end TiltedIsing.Impl.Reference.GMT17Native
