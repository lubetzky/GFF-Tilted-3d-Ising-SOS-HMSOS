-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import TiltedIsing.Impl.RG.JetKernelOriginReadoutBound
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import all TiltedIsing.Impl.Reference.GMT17NativeChartCalibratedSecond
import Mathlib.Tactic

/-! # Quadratic quartic budget at the calibrated second shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem normalize_one {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) :
    V.normalize 1 = V := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

private theorem chartReadout_quartic_congr {p : Fin 2 → ℝ × ℝ} (A B : JetKernel p) (t : ℝ)
    (he : A.value 4 = B.value 4) :
    (A.localReadout t).quartic = (B.localReadout t).quartic := by
  change A.symbol 3 id 0 = B.symbol 3 id 0
  unfold JetKernel.symbol
  simp only [he]

private theorem chartReadout_quartic_le_of_normAt_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ b s M : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hK : K.normAt κ b s ≤ ENNReal.ofReal M) (hM : 0 ≤ M) :
    ‖(K.localReadout s).quartic‖ ≤ 24 / b ^ 4 * M := by
  have hF : K.FiniteAt κ b s := hK.trans_lt ENNReal.ofReal_lt_top
  have h := hF.localReadout_quartic_bound hκ hb hs
  have hm : (K.normAt κ b s).toReal ≤ M :=
    (ENNReal.toReal_le_toReal hF.ne ENNReal.ofReal_ne_top).mpr hK |>.trans_eq
      (ENNReal.toReal_ofReal hM)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hb 4)).mpr
  linarith only [h, hm]

/-- The entire raw branching part is bounded quadratically and the
entire unary fast part is bounded linearly at half scale. -/
theorem chartCanonicalFast_normAt_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ} (P : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hb : 0 < b) (hr : (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (j : ℕ) (V : JetKernel p) :
    let G := jetKernelCanonicalIntegration (fun _ => g)
    let S := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
    (G.selfPart j V).normAt κ b (s / 2) ≤ ENNReal.ofReal S * V.normAt κ b s ∧
    ∀ x : ℝ, 0 ≤ x → V.normAt κ b s ≤ ENNReal.ofReal x → (c₁ / cΓ) * x ≤ 1 →
      (G.branchingPart j V).normAt κ b (s / 2) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) := by
  intro G S
  have hA : JetKernel.OneStepNormEstimate κ b s c₁ cΓ jetKernelOneStepSelfConstant 0 1
      (G.branchingDatum j) (G.selfDatum j) (G.branching j) (G.self j) :=
    P.oneStepEstimate b 0 1 hb (by norm_num)
  have h1 : ‖(1 : ℂ) - 1‖ ≤ 0 := by simp
  have h2 : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by simpa using hr
  constructor
  · have h := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate j κ b s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA h1 h2 V
    rw [normalize_one] at h
    exact ((G.selfPart j V).normAt_half_le_pretrimNorm κ b s P.kappa_nonneg P.scale_pos.le).trans h
  · intro x hx hV hsmall
    have h := G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ b s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA h1 h2 V x hx hV (div_nonneg P.line_pos.le P.gram_pos.le) hsmall
    rw [normalize_one] at h
    exact ((G.branchingPart j V).normAt_half_le_pretrimNorm κ b s P.kappa_nonneg P.scale_pos.le).trans h

private theorem chartPrepared_quartic_eq_carry (C : KernelChart) (hc : C.loc = .sine)
    (h : Hist 1) (B : JetKernel C.p) (t : ℝ) :
    ((C.input h (C.next (j := 0) h B)).localReadout t).quartic =
      (h (Fin.last 1)).1.2.2 := by
  let u := (h (Fin.last 1)).1.2.2
  let Q := ((C.embed 1 ⟨(h (Fin.last 1)).1.1, (h (Fin.last 1)).1.2.1, 0⟩).add
      (C.rem 1 B)).normalize (1 + KernelChart.z h)
  have hR := (C.rem_isIrrelevant 1 B).2.2
  have he (a : Fin 4 → JetLeg) (x : Fin 4 → Position) (ha : jetWordOrder a < 1) :
      Q.value 4 a x = 0 := by
    have hloc : (C.embed 1 ⟨(h (Fin.last 1)).1.1, (h (Fin.last 1)).1.2.1, 0⟩).value 4 a x = 0 := by
      unfold KernelChart.embed
      rw [hc]
      simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, JetKernel.smul,
        jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
        sineSlope_value_eq_zero_of_ne_two _ _ _ (by decide : 4 ≠ 2)]
    simp only [Q, JetKernel.normalize, JetKernel.add, hloc, hR a ha x, add_zero, mul_zero]
  rw [secondRestart_input_eq]
  change (Q.add (jetLocalQuartic C.p u)).symbol 3 id 0 = u
  refine Eq.trans ?_ (jetLocalQuartic_symbol C.p u 0)
  rw [JetKernel.symbol_at_zero, JetKernel.symbol_at_zero]
  apply tsum_congr
  intro x
  have h0 : jetWordOrder (fun i : Fin 4 => (id i, JetMultiIndex.zero)) < 1 := by
    simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  simp only [JetKernel.add, he _ x.val h0, zero_add]

/-- The linear carry cancels at the actual prepared chart prefix.
The sole unary contribution is controlled by its sextic and higher
incoming mass. Every branching order is included in the quadratic term. -/
theorem chartCalibratedSecond_quartic_le_of_prepared_mass (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi)
    {κ b c₁ cΓ X Y η : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hη : 0 ≤ η) :
    let C := chartTwoStartUnitCandidate D
    let s := infraredScale D 1
    let V := C.input h (C.next (j := 0) h B)
    JetKernelTreeShellControl (C.pair h) κ s c₁ cΓ →
    (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    V.normAt κ b s ≤ ENNReal.ofReal (X * η) →
    (chartHigherDegree V).normAt κ b s ≤ ENNReal.ofReal (Y * η ^ 2) →
    (c₁ / cΓ) * (X * η) ≤ 1 →
    let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
    ‖L / 2 - (h (Fin.last 1)).1.2.2 / 2‖ ≤
      (12 / b ^ 4 * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * Y +
        2 * (c₁ / cΓ) * X ^ 2)) * η ^ 2 := by
  intro C s V P hres hV hH hsmall L
  let t := infraredScale D 2
  let G := jetKernelCanonicalIntegration (fun _ => C.pair h)
  let S := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let M := S * (Y * η ^ 2)
  let N := 2 * (c₁ / cΓ) * (X * η) ^ 2
  have hs : 0 < s := P.scale_pos
  have ht₀ : t = s / 2 := infraredScale_succ D 1
  have ht : 0 < t := ht₀.symm ▸ half_pos hs
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity [P.line_pos, P.gram_pos]
  have hbnd := chartCanonicalFast_normAt_le_of_shellControl P hb hres 1 V
  have hhigh := (chartCanonicalFast_normAt_le_of_shellControl P hb hres 1 (chartHigherDegree V)).1
  have hSM : (G.selfPart 1 (chartHigherDegree V)).normAt κ b t ≤ ENNReal.ofReal M := by
    rw [ht₀, ENNReal.ofReal_mul hS]
    exact hhigh.trans (mul_le_mul' le_rfl hH)
  have hBN : (G.branchingPart 1 V).normAt κ b t ≤ ENNReal.ofReal N := by
    rw [ht₀]
    exact hbnd.2 _ (mul_nonneg hX hη) hV hsmall
  have hF : V.FiniteAt κ b s := hV.trans_lt ENNReal.ofReal_lt_top
  have hFt : V.FiniteAt κ b t := by
    rw [ht₀]
    exact V.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      ((V.pretrimNorm_le_twice_normAt κ b s hb hs).trans_lt (ENNReal.mul_lt_top (by norm_num) hF))
  have hFS : (G.selfPart 1 V).FiniteAt κ b t := by
    rw [ht₀]
    exact hbnd.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF)
  have hFB : (G.branchingPart 1 V).FiniteAt κ b t := hBN.trans_lt ENNReal.ofReal_lt_top
  have he : chartHigherDegree V = chartHigherDegree (chartHigherDegree V) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [chartHigherDegree]
    split_ifs <;> rfl
  have hSq := chartReadout_quartic_congr (G.selfPart 1 V) (G.selfPart 1 (chartHigherDegree V)) t
    (chartSelfPart_value_eq_of_high_agree _ 1 _ _ he 4 le_rfl)
  have hC : (V.localReadout t).quartic = (h (Fin.last 1)).1.2.2 :=
    chartPrepared_quartic_eq_carry C rfl h B t
  have hread : L = (h (Fin.last 1)).1.2.2 +
      ((G.selfPart 1 (chartHigherDegree V)).localReadout t).quartic +
      ((G.branchingPart 1 V).localReadout t).quartic := by
    change (((V.add (G.selfPart 1 V)).add (G.branchingPart 1 V)).localReadout t).quartic = _
    rw [(hFt.add hFS ht.le).localReadout_add hFB hκ hb ht,
      hFt.localReadout_add hFS hκ hb ht]
    simp only [JetLocalCoefficients.add, hSq, show (V.localReadout t).quartic = _ from hC]
  rw [hread]
  let U := ((G.selfPart 1 (chartHigherDegree V)).localReadout t).quartic
  let W := ((G.branchingPart 1 V).localReadout t).quartic
  rw [show ((h (Fin.last 1)).1.2.2 + U + W) / 2 - (h (Fin.last 1)).1.2.2 / 2 = (U + W) / 2 by ring,
    norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (‖U‖ + ‖W‖) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (24 / b ^ 4 * M + 24 / b ^ 4 * N) / 2 := by
      exact div_le_div_of_nonneg_right (add_le_add
        (chartReadout_quartic_le_of_normAt_le _ hκ.le hb ht hSM hM)
        (chartReadout_quartic_le_of_normAt_le _ hκ.le hb ht hBN hN)) (by norm_num)
    _ = _ := by dsimp only [M, N, S]; ring

end TiltedIsing.Impl.Reference.GMT17Native
