-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubbleMoment
import TiltedIsing.Impl.Reference.NativeUVInputC3AmbientBand
import Mathlib.Tactic

/-! # The starting-scale gain for the smoothed free bubble -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem topHalf_eq_unit_succ (L : ℝ) (hL : 0 < L) (h M : ℕ)
    (hh : h ≤ M) (ω : Bool) :
    nativeUVC3TopBubble L hL ⟨1/2, by norm_num⟩ h M ω =
      nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h (M+1) ω := by
  have hcut (n : ℤ × ℤ) :
      nativeUVC3TopCutoff L ⟨1/2, by norm_num⟩ M n = nativeUVC3ScaleCutoff L (M+1 : ℕ) n := by
    unfold nativeUVC3TopCutoff nativeUVC3ScaleCutoff
    rw [Nat.cast_add, Nat.cast_one, neg_add_rev, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hBand (x : ℝ × ℝ) :
      nativeUVC3TopSpatialBand L hL ⟨1/2, by norm_num⟩ h M ω x =
        nativeUVC3SpatialBand L hL h (M+1) ω x := by
    unfold nativeUVC3TopSpatialBand nativeUVC3SpatialBand nativeUVC3TopBandMultiplier nativeUVC3BandMultiplier
    simp only [hcut]
  funext x
  unfold nativeUVC3TopBubble
  simp only [hBand, nativeUVC3TopSpatialBand_one L hL (h : ℤ) (M+1) (by exact_mod_cast hh.trans (Nat.le_succ M))]

private theorem topUnit_at_start_eq_zero (L : ℝ) (hL : 0 < L) (h : ℕ) (ω : Bool) :
    nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h h ω = 0 := by
  funext x
  simp [nativeUVC3TopBubble, nativeUVC3TopSpatialBand_one L hL (h : ℤ) h le_rfl,
    nativeUVC3SpatialBand, nativeUVC3BandMultiplier]

/-- The signed free bubble of the transported band has weighted second
moment of order (4^{-h}) uniformly over its upper cutoff. Each finite
difference adds a partial shell, and the geometric sum starts at (h). -/
theorem nativeUVC3TopBubble_weightedMoment_le (ω : Bool) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L)
      (t : NativeUVC3TopDilation) (h M : ℕ), 1 ≤ L → h ≤ M →
      (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), referenceUV_bubbleWeight κ x *
        ‖nativeUVC3TopBubble L hL t h M ω x‖) ≤ C * (1/4 : ℝ)^h := by
  obtain ⟨κ,C,hκ,hC,H⟩ := nativeUVC3TopBubble_sub_unit_weightedMoment ω
  refine ⟨κ, (7/3)*C,hκ,by positivity,?_⟩
  intro L hL t h M hL₁ hh
  let U (n : ℕ) := nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h n ω
  let E := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let f (G : (ℝ × ℝ) → ℂ) := ∫ x in E, referenceUV_bubbleWeight κ x * ‖G x‖
  have hW : Continuous (referenceUV_bubbleWeight κ) := by
    unfold referenceUV_bubbleWeight
    fun_prop
  have htri (X Y : (ℝ × ℝ) → ℂ) (hX : Continuous X) (hY : Continuous Y) :
      f X ≤ f Y + f (X-Y) := by
    let F (G : (ℝ × ℝ) → ℂ) := fun x => referenceUV_bubbleWeight κ x * ‖G x‖
    have hi (G : (ℝ × ℝ) → ℂ) (hG : Continuous G) : Integrable (F G) (volume.restrict E) :=
      (hW.mul hG.norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    rw [show f Y + f (X-Y) = ∫ x in E, F Y x + F (X-Y) x from
      (integral_add (hi Y hY) (hi (X-Y) (hX.sub hY))).symm]
    refine setIntegral_mono_on (hi X hX) ((hi Y hY).add (hi _ (hX.sub hY)))
      measurableSet_closedBall fun x _ => ?_
    dsimp only [F, Pi.sub_apply]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold referenceUV_bubbleWeight; positivity)
    simpa only [sub_add_cancel, add_comm ‖X x - Y x‖ ‖Y x‖] using
      (norm_add_le (X x - Y x) (Y x))
  have hpow (n : ℕ) : ((2 : ℝ)^n)⁻¹^2 = (1/4 : ℝ)^n := by
    rw [← inv_pow, ← pow_mul, mul_comm n, pow_mul]
    norm_num
  have hsum (n : ℕ) (hn : h ≤ n) : f (U n) ≤ (4/3)*C*((1/4 : ℝ)^h - (1/4 : ℝ)^n) := by
    induction n with
    | zero =>
      have he : h = 0 := by omega
      subst h
      change f (nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ (↑(0 : ℕ) : ℤ) 0 ω) ≤ _
      rw [topUnit_at_start_eq_zero]
      simp [f]
    | succ n ih =>
      by_cases he : h = n+1
      · subst h
        change f (nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ (↑(n+1 : ℕ) : ℤ) (n+1) ω) ≤ _
        rw [topUnit_at_start_eq_zero]
        simp [f]
      have hprev : h ≤ n := by omega
      have hc (i : ℕ) : Continuous (U i) := nativeUVC3TopBubble_continuous L hL _ h i ω
      have hΔ := H L hL ⟨1/2, by norm_num⟩ h n κ hL₁ hprev le_rfl
      rw [topHalf_eq_unit_succ L hL h n hprev, hpow] at hΔ
      calc
        f (U (n+1)) ≤ f (U n) + f (U (n+1)-U n) := htri _ _ (hc _) (hc _)
        _ ≤ (4/3)*C*((1/4 : ℝ)^h - (1/4 : ℝ)^n) + C*(1/4 : ℝ)^n :=
          add_le_add (ih hprev) hΔ
        _ = _ := by rw [pow_succ]; ring
  have hΔ := H L hL t h M κ hL₁ hh le_rfl
  rw [hpow] at hΔ
  exact ((htri _ _ (nativeUVC3TopBubble_continuous L hL t h M ω)
    (nativeUVC3TopBubble_continuous L hL _ h M ω)).trans (add_le_add (hsum M hh) hΔ)).trans
    (by nlinarith only [mul_nonneg hC.le (show 0 ≤ (1/4 : ℝ)^M by positivity),
      mul_nonneg hC.le (show 0 ≤ (1/4 : ℝ)^h by positivity)])

/-- The free initial value of the source-convolved quadratic scalar is
bounded by (C4^{-h}), uniformly over compact positive Gaussian widths,
periods at least one, and the full transported upper cutoff interval. -/
theorem nativeUVC3TopBubble_smoothed_le (K : Set ℝ) (hK : IsCompact K)
    (hpos : K ⊆ Set.Ioi 0) (ω : Bool) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (w : ℝ) (hw : w ∈ K)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
      (t : NativeUVC3TopDilation) (h M : ℕ), 1 ≤ L → h ≤ M →
      let V := nativeUVTorusPotential L w hL (hpos hw)
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z *
        ‖referenceUV_smoothBubble L V (nativeUVC3TopBubble L hL t h M ω) z‖ₑ) ≤
        ENNReal.ofReal (C * (1/4 : ℝ)^h) := by
  obtain ⟨κ,C,hκ,hC,H⟩ := nativeUVC3TopBubble_weightedMoment_le ω
  obtain ⟨D,hD,J⟩ := nativeUVC3TopBubbleDifference_smoothing_le K hK hpos κ hκ.le
  refine ⟨κ,(D+1)*C,hκ,by positivity,?_⟩
  intro w hw L _ hL t h M hL₁ hh V
  have hSmooth := J w hw L hL hL₁ ⟨1, by norm_num⟩ t h h M ω
  dsimp only at hSmooth
  rw [topUnit_at_start_eq_zero, sub_zero] at hSmooth
  refine hSmooth.trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ D+1)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
    (ENNReal.ofReal_le_ofReal (H L hL t h M hL₁ hh))

end TiltedIsing.Impl.Reference
