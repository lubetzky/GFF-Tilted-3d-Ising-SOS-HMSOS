-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedSuffix
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import all TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import Mathlib.Tactic

/-! # The separate higher-degree mass of the inherited marked family -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem mixedMark_high_joinedNorm_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (chartHigherDegree K) κ b s ≤ wickJoinedNormAt K κ b s := by
  unfold wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : 4 < n + 2
  · simp only [chartHigherDegree, ite_eq_left hn, le_refl]
  · simp only [chartHigherDegree, ite_eq_right hn, enorm_zero, mul_zero, tsum_zero, zero_le]

private theorem mixedMark_high_irrelevant {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    (chartHigherDegree K).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    simp [chartHigherDegree]
  · intro a ha x
    simp [chartHigherDegree]
  · intro a ha x
    simp [chartHigherDegree]

private theorem mixedMark_high_normalize {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (ζ : ℂ) :
    chartHigherDegree (K.normalize ζ) = (chartHigherDegree K).normalize ζ := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n <;> simp [chartHigherDegree, JetKernel.normalize, hn]

/-- All three printed receiving corrections act only on the two-leg
and four-leg rows of the given normalized output. -/
theorem printedPreparedReceivingRepresentative_high_eq
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) :
    chartHigherDegree (printedPreparedReceivingRepresentative D l K) = chartHigherDegree K := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · simp only [chartHigherDegree, ite_eq_left hn, printedPreparedReceivingRepresentative, JetKernel.add,
      (chartTwoStartUnitCandidate D).sineRem_value_eq_of_four_lt rfl l K n hn a x,
      inheritedQuarticMark_zero_of_four_lt D l K n hn a x,
      receivingQuadratic_value_eq_zero_of_ne_two D l K n (by omega) a x, add_zero]
  · simp only [chartHigherDegree, ite_eq_right hn]

private theorem mixedMark_high_unary_eq {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepCanonicalSelfIndex)
    (K : JetKernel p) (ζ : ℂ) :
    chartHigherDegree ((JetKernel.oneStepCanonicalSelf g d K).normalize ζ) =
      chartHigherDegree ((JetKernel.oneStepCanonicalSelf g d (chartHigherDegree K)).normalize ζ) := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · have hHigh (q : ℕ) (hq : 4 < q) : K.value q = (chartHigherDegree K).value q := by
      funext a x
      simp only [chartHigherDegree, ite_eq_left hq]
    have he := chartCanonicalSelf_value_eq_of_high_agree g d K (chartHigherDegree K) hHigh n hn.le a x
    simp only [chartHigherDegree, ite_eq_left hn, JetKernel.normalize, he]
  · simp only [chartHigherDegree, ite_eq_right hn]

private theorem mixedMark_high_half_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    wickJoinedNormAt (chartHigherDegree K) κ b (s / 2) ≤
      (wickJoinedReweight K κ s).pretrimNorm κ b s :=
  (mixedMark_high_joinedNorm_le K κ b (s / 2)).trans
    (wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ hs)

/-- Above degree four, the next marked family receives its carry and
fast unary terms from the previous higher-degree marked mass. Its
branching source uses the full marked mass times one ordinary activity. -/
theorem printedPreparedMixedMark_high_receivingStep
    (D : InfraredShellData) (l : ℕ)
    {g : JetKernelOneStepPairingData chartCellFermi} {κ b c₁ cΓ x m y : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I J : Type} (canonical printed : I → JetKernel chartCellFermi) (mark : J → JetKernel chartCellFermi)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hy : 0 ≤ y) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hSides : (∑' i, wickJoinedNormAt (canonical i) κ b (infraredScale D l)) +
      (∑' i, wickJoinedNormAt (printed i) κ b (infraredScale D l)) ≤ ENNReal.ofReal x)
    (hMark : (∑' i, wickJoinedNormAt (mark i) κ b (infraredScale D l)) ≤ ENNReal.ofReal m)
    (hHigh : (∑' i, wickJoinedNormAt (chartHigherDegree (mark i)) κ b (infraredScale D l)) ≤
      ENNReal.ofReal y) :
    let t := infraredScale D (l + 1)
    let fast : (JetKernelOneStepCanonicalSelfIndex × J) ⊕ SingleMarkBranchIx I J → JetKernel chartCellFermi :=
      Sum.elim (fun a => (JetKernel.oneStepCanonicalSelf g a.1 (mark a.2)).normalize ζ)
        (preparedParentMixedBranchTerm g canonical printed mark ζ)
    let next := Sum.elim (fun i => (mark i).normalize ζ)
      (fun a => printedPreparedReceivingRepresentative D (l + 1) (fast a))
    (∑' i, wickJoinedNormAt (chartHigherDegree (next i)) κ b t) ≤ ENNReal.ofReal
      (((2 : ℝ) ^ (-(15 / 16 : ℝ)) +
        4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * y +
        2 * (c₁ / cΓ) * x * m) := by
  intro t fast next
  let s := infraredScale D l
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hL : 0 ≤ L := by
    have H := jetKernelOneStep_le_self_constant 0
    norm_num at H
    dsimp only [L]
    positivity
  have hlam : 0 ≤ lam := div_nonneg S.line_pos.le S.gram_pos.le
  have hζ : ζ ≠ 0 := by
    intro h
    simp [h] at hz
    norm_num at hz
  have ht : t = s / 2 := infraredScale_succ D l
  have hcarry : (∑' i, wickJoinedNormAt (chartHigherDegree ((mark i).normalize ζ)) κ b t) ≤
      ENNReal.ofReal (c * y) := by
    simp_rw [mixedMark_high_normalize, ht]
    rw [ENNReal.ofReal_mul hc]
    refine (ENNReal.tsum_le_tsum (fun i => wickJoinedNormAt_irrelevant_carry_bound
      (mixedMark_high_irrelevant (mark i)) ζ hz κ b s hκ (zero_le_one.trans hb) S.scale_pos)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hHigh _
  have hself := mixedMark_self_joinedPretrim_le S hκ (zero_lt_one.trans_le hb)
    ζ hz hreserve (fun i => chartHigherDegree (mark i)) hHigh
  have hself' : (∑' a : JetKernelOneStepCanonicalSelfIndex × J,
      wickJoinedNormAt (chartHigherDegree (fast (.inl a))) κ b t) ≤ ENNReal.ofReal (L * y) := by
    refine (ENNReal.tsum_le_tsum (fun a => ?_)).trans hself
    change wickJoinedNormAt
      (chartHigherDegree ((JetKernel.oneStepCanonicalSelf g a.1 (mark a.2)).normalize ζ)) κ b t ≤ _
    rw [mixedMark_high_unary_eq, ht]
    exact mixedMark_high_half_le _ hκ S.scale_pos
  have hbranch := preparedParentMixedBranch_joinedPretrim_le S hκ (zero_lt_one.trans_le hb)
    ζ hζ hreserve canonical printed mark hx hm hsmall hSides hMark
  have hbranch' : (∑' a : SingleMarkBranchIx I J, wickJoinedNormAt
      (chartHigherDegree (fast (.inr a))) κ b t) ≤ ENNReal.ofReal (2 * lam * x * m) := by
    refine (ENNReal.tsum_le_tsum (fun a => ?_)).trans hbranch
    rw [ht]
    exact mixedMark_high_half_le (fast (.inr a)) hκ S.scale_pos
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' i, wickJoinedNormAt (chartHigherDegree ((mark i).normalize ζ)) κ b t) +
    (∑' a, wickJoinedNormAt
      (chartHigherDegree (printedPreparedReceivingRepresentative D (l + 1) (fast a))) κ b t) ≤ _
  simp_rw [printedPreparedReceivingRepresentative_high_eq]
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  refine (add_le_add hcarry (add_le_add hself' hbranch')).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
