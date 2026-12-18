-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeGain
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeGain
import Mathlib.Tactic

/-! # Free quadratic cutoff comparison for arbitrary upper dilations -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private noncomputable def bubbleMomentDistance (L κ : ℝ) (X Y : ℝ × ℝ → ℂ) : ℝ :=
  ∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), referenceUV_bubbleWeight κ x * ‖X x - Y x‖

private theorem bubbleMomentDistance_triangle (L κ : ℝ) (X Y Z : ℝ × ℝ → ℂ)
    (hX : Continuous X) (hY : Continuous Y) (hZ : Continuous Z) :
    bubbleMomentDistance L κ X Z ≤
      bubbleMomentDistance L κ X Y + bubbleMomentDistance L κ Y Z := by
  let A := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let g (P Q : ℝ × ℝ → ℂ) x := referenceUV_bubbleWeight κ x * ‖P x-Q x‖
  have hW : Continuous (referenceUV_bubbleWeight κ) := by
    unfold referenceUV_bubbleWeight
    fun_prop
  have hI (P Q : ℝ × ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q) :
      Integrable (g P Q) (volume.restrict A) :=
    (hW.mul (hP.sub hQ).norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  change (∫ x in A, g X Z x) ≤ (∫ x in A, g X Y x) + ∫ x in A, g Y Z x
  rw [← integral_add (hI X Y hX hY) (hI Y Z hY hZ)]
  refine setIntegral_mono_on (hI X Z hX hZ) ((hI X Y hX hY).add (hI Y Z hY hZ))
    measurableSet_closedBall fun x _ => ?_
  simp only [g, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold referenceUV_bubbleWeight; positivity)
  rw [← show (X x-Y x) + (Y x-Z x) = X x-Z x by abel]
  exact norm_add_le _ _

private theorem bubbleMomentDistance_self (L κ : ℝ) (X : ℝ × ℝ → ℂ) :
    bubbleMomentDistance L κ X X = 0 := by
  simp [bubbleMomentDistance]

private theorem bubbleMomentDistance_comm (L κ : ℝ) (X Y : ℝ × ℝ → ℂ) :
    bubbleMomentDistance L κ X Y = bubbleMomentDistance L κ Y X := by
  simp only [bubbleMomentDistance, norm_sub_rev]

private theorem geometric_tail_of_triangle {X : Type*}
    (D : X → X → ℝ) (hself : ∀ x, D x x = 0)
    (U : ℕ → X) (htri : ∀ i j k, D (U i) (U k) ≤ D (U i) (U j) + D (U j) (U k))
    (C : ℝ) (M : ℕ) (hstep : ∀ n, M ≤ n → D (U (n+1)) (U n) ≤ C*(1/4 : ℝ)^n) :
    ∀ n, M ≤ n → D (U n) (U M) ≤ (4/3)*C*((1/4 : ℝ)^M - (1/4 : ℝ)^n) := by
  intro n hn
  induction n with
  | zero =>
    have hm : M = 0 := by omega
    subst M
    simp [hself]
  | succ n ih =>
    by_cases hM : M = n+1
    · subst M
      simp [hself]
    have hMn : M ≤ n := by omega
    calc
      _ ≤ D (U (n+1)) (U n) + D (U n) (U M) := htri _ _ _
      _ ≤ C*(1/4 : ℝ)^n + (4/3)*C*((1/4 : ℝ)^M - (1/4 : ℝ)^n) :=
        add_le_add (hstep n hMn) (ih hMn)
      _ = _ := by rw [pow_succ]; ring

private theorem geometric_compare_cutoffs {X : Type*} (D : X → X → ℝ)
    (U V P Q : X) (x y C : ℝ) (hC : 0 ≤ C) (hy : 0 ≤ y)
    (htri₁ : D Q P ≤ D Q V + D V P) (htri₂ : D V P ≤ D V U + D U P)
    (hlo : D U P ≤ C*x) (hhi : D Q V ≤ C*y) (hmid : D V U ≤ (4/3)*C*(x-y)) :
    D Q P ≤ (7/3)*C*x := by
  calc
    _ ≤ D Q V + D V P := htri₁
    _ ≤ D Q V + (D V U + D U P) := add_le_add le_rfl htri₂
    _ ≤ C*y + ((4/3)*C*(x-y) + C*x) := add_le_add hhi (add_le_add hmid hlo)
    _ ≤ _ := by nlinarith only [mul_nonneg hC hy]

/-- Changing both the integer upper cutoff and its real dilation costs
at most the geometric tail from the smaller upper cutoff, uniformly
in the period and the fixed lower scale (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopBubbleDifference_weightedMoment_le (ω : Bool) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L)
      (t t' : NativeUVC3TopDilation) (h M M' : ℕ), 1 ≤ L → h ≤ M → M ≤ M' →
      (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), referenceUV_bubbleWeight κ x *
        ‖nativeUVC3TopBubble L hL t' h M' ω x - nativeUVC3TopBubble L hL t h M ω x‖) ≤
        C * (1/4 : ℝ)^M := by
  obtain ⟨κ, C, hκ, hC, H⟩ := nativeUVC3TopBubble_sub_unit_weightedMoment ω
  refine ⟨κ, (7/3)*C, hκ, by positivity, ?_⟩
  intro L hL t t' h M M' hL₁ hh hMM'
  let U n := nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h n ω
  let D := bubbleMomentDistance L κ
  let V := nativeUVC3TopBubble L hL t h M ω
  let W := nativeUVC3TopBubble L hL t' h M' ω
  have hU (n : ℕ) : Continuous (U n) := nativeUVC3TopBubble_continuous L hL _ h n ω
  have hV : Continuous V := nativeUVC3TopBubble_continuous L hL t h M ω
  have hW : Continuous W := nativeUVC3TopBubble_continuous L hL t' h M' ω
  have hpow (n : ℕ) : ((2 : ℝ)^n)⁻¹^2 = (1/4 : ℝ)^n := by
    rw [← inv_pow, ← pow_mul, mul_comm n, pow_mul]
    norm_num
  have hpartial (τ : NativeUVC3TopDilation) (n : ℕ) (hn : h ≤ n) :
      D (nativeUVC3TopBubble L hL τ h n ω) (U n) ≤ C*(1/4 : ℝ)^n := by
    simpa only [D, bubbleMomentDistance, U, hpow, Pi.sub_apply] using
      H L hL τ h n κ hL₁ hn le_rfl
  have hstep (n : ℕ) (hn : h ≤ n) : D (U (n+1)) (U n) ≤ C*(1/4 : ℝ)^n := by
    rw [show U (n+1) = nativeUVC3TopBubble L hL ⟨1/2, by norm_num⟩ h n ω from
      (topHalf_eq_unit_succ L hL h n hn ω).symm]
    exact hpartial _ n hn
  have htail := geometric_tail_of_triangle D (bubbleMomentDistance_self L κ) U
    (fun i j k => bubbleMomentDistance_triangle L κ _ _ _ (hU i) (hU j) (hU k))
    C M (fun n hn => hstep n (hh.trans hn)) M' hMM'
  have hlow : D (U M) V ≤ C*(1/4 : ℝ)^M :=
    (bubbleMomentDistance_comm L κ (U M) V).trans_le (hpartial t M hh)
  change D W V ≤ _
  exact geometric_compare_cutoffs D (U M) (U M') V W _ _ C hC.le (by positivity)
    (bubbleMomentDistance_triangle L κ _ _ _ hW (hU _) hV)
    (bubbleMomentDistance_triangle L κ _ _ _ (hU _) (hU _) hV)
    hlow (hpartial t' M' (hh.trans hMM')) htail

/-- The free Gaussian-smoothed scalar therefore has the cutoff gain
`C4^{-M}` when comparing any two upper cutoffs (M' \ge M) and
any two dilations in the transported compact interval. -/
theorem nativeUVC3TopBubbleDifference_smoothed_le (K : Set ℝ) (hK : IsCompact K)
    (hpos : K ⊆ Set.Ioi 0) (ω : Bool) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (w : ℝ) (hw : w ∈ K)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
      (t t' : NativeUVC3TopDilation) (h M M' : ℕ), 1 ≤ L → h ≤ M → M ≤ M' →
      let V := nativeUVTorusPotential L w hL (hpos hw)
      let B := nativeUVC3TopBubble L hL t' h M' ω - nativeUVC3TopBubble L hL t h M ω
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖referenceUV_smoothBubble L V B z‖ₑ) ≤
        ENNReal.ofReal (C * (1/4 : ℝ)^M) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := nativeUVC3TopBubbleDifference_weightedMoment_le ω
  obtain ⟨D, hD, J⟩ := nativeUVC3TopBubbleDifference_smoothing_le K hK hpos κ hκ.le
  refine ⟨κ, (D+1)*C, hκ, by positivity, ?_⟩
  intro w hw L _ hL t t' h M M' hL₁ hh hMM' V B
  refine (J w hw L hL hL₁ t t' h M M' ω).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ D+1)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
    (ENNReal.ofReal_le_ofReal (H L hL t t' h M M' hL₁ hh hMM'))

end TiltedIsing.Impl.Reference
