-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartCalibratedSecond
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.JetKernelTruncation
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import all TiltedIsing.Impl.Reference.GMT17NativeChartCalibratedSecond
import TiltedIsing.Impl.RG.JetKernelSelfLocalCongruence
import Mathlib.Tactic

/-! # The degree reserve for the second-shell unary fast quartic -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Retain the sectors above the quartic, with the original coordinates,
signs, and phase law. -/
noncomputable def chartHigherDegree {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : JetKernel p where
  value n a x := if 4 < n then K.value n a x else 0
  antisymmetric n a x π := by split_ifs <;> simp [K.antisymmetric]
  support n a h x := by split_ifs <;> simp [K.support n a h x]
  translate n a x z := by split_ifs <;> simp [K.translate]

/-- Selecting high degrees costs at most one in the full weighted norm. -/
theorem chartHigherDegree_normAt_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ b s : ℝ) :
    (chartHigherDegree K).normAt κ b s ≤ K.normAt κ b s := by
  rw [(chartHigherDegree K).normAt_eq_coefficientMass, K.normAt_eq_coefficientMass]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [JetKernel.coefficientNormMass, chartHigherDegree]
  split_ifs <;> simp

private theorem chartCanonicalSelf_value_eq_of_high_agree
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (V W : JetKernel p)
    (h : ∀ n, 4 < n → V.value n = W.value n)
    (n : ℕ) (hn : 4 ≤ n) (a : Fin n → JetLeg) (x : Fin n → Position) :
    (JetKernel.oneStepCanonicalSelf g z V).value n a x =
      (JetKernel.oneStepCanonicalSelf g z W).value n a x := by
  by_cases he : n = z.datum.external
  · subst n
    have hlen : 4 < (z.datum.family.words 0).length := by
      rw [jetKernelOneStep_single_word_length z.datum.family]
      have hp := z.pairs_pos
      have ht : 4 < z.datum.pairs + z.datum.pairs + z.datum.external := by omega
      exact ht
    change (JetKernel.oneStepColorContraction g 1 z.datum _).value _ a x =
      (JetKernel.oneStepColorContraction g 1 z.datum _).value _ a x
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value]
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    unfold jetKernelOneStepNormalizedContraction
    congr 1
    unfold jetKernelOneStepContraction
    congr 1
    apply tsum_congr
    intro y
    simp only [jetKernelOneStepInputProduct, Fin.prod_univ_one, jetKernelOneStepMaskedInput,
      h _ hlen]
  · rw [jetCanonicalSelf_value_eq_zero_of_ne g z _ n a x he,
      jetCanonicalSelf_value_eq_zero_of_ne g z _ n a x he]

/-- The unary fast term in output degree four or higher sees only
the degrees above the quartic. This holds before summing datum terms. -/
theorem chartSelfPart_value_eq_of_high_agree
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ)
    (V W : JetKernel p) (h : chartHigherDegree V = chartHigherDegree W)
    (n : ℕ) (hn : 4 ≤ n) :
    ((jetKernelCanonicalIntegration g).selfPart j V).value n =
      ((jetKernelCanonicalIntegration g).selfPart j W).value n := by
  funext a x
  have hh (m : ℕ) (hm : 4 < m) : V.value m = W.value m := by
    have he := congrArg (fun K : JetKernel p => K.value m) h
    funext b y
    simpa only [chartHigherDegree, ite_eq_left hm] using congrFun (congrFun he b) y
  exact tsum_congr fun z => chartCanonicalSelf_value_eq_of_high_agree (g j) z V W hh n hn a x

private theorem chartSineRestart_higherDegree (C : KernelChart) (hc : C.loc = .sine)
    (h : Hist 1) (B : JetKernel C.p) :
    chartHigherDegree (C.input h (C.next (j := 0) h B)) =
      (chartHigherDegree B).normalize (1 + KernelChart.z h) := by
  rw [secondRestart_input_eq]
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · have h2 : n ≠ 2 := by omega
    have h4 : n ≠ 4 := by omega
    have hq : (jetLocalQuartic C.p (h (Fin.last 1)).1.2.2).value n a x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite, h4]
    have hl : (C.embed 1 ⟨(h (Fin.last 1)).1.1, (h (Fin.last 1)).1.2.1, 0⟩).value n a x = 0 := by
      unfold KernelChart.embed
      rw [hc]
      simp only [JetKernel.add, JetKernel.finSum, JetKernel.smul,
        JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hn,
        fun w e => sineSlope_value_eq_zero_of_ne_two C.p w e h2 a x, mul_zero,
        Finset.sum_const_zero, add_zero]
    simp only [chartHigherDegree, ite_eq_left hn, JetKernel.add, JetKernel.normalize,
      hl, zero_add, hq, add_zero, C.sineRem_value_eq_of_four_lt hc 1 B n hn a x]
  · simp only [chartHigherDegree, ite_eq_right hn, JetKernel.normalize, mul_zero]

/-- Trimming, the kinetic subtraction and lower-degree reinsertions
leave exactly the degree-normalized predecessor above four legs. -/
theorem chartCalibratedRestart_higherDegree (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) :
    let C := chartTwoStartUnitCandidate D
    chartHigherDegree (C.input h (C.next (j := 0) h B)) =
      (chartHigherDegree B).normalize (1 + KernelChart.z h) :=
  chartSineRestart_higherDegree (chartTwoStartUnitCandidate D) rfl h B

end TiltedIsing.Impl.Reference.GMT17Native
