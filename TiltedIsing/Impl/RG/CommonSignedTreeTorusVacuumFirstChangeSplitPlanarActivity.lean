-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumThinActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumFatActivity
import Mathlib.Tactic

/-! # Spatial and source reserves in the first planar integration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- The actual planar split activities retain enough pressure to spend
an extra (p/8) per input edge. This pays either the size of a large
endpoint or the image choices from the source allocation. -/
theorem vacuumPlanarSplitActivity_withSizeReserve_le_of_gram_and_packing
    {Ξ ι : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C₀) (z : ι)
    (u m a p η : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a) (hp : 0 < p)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (hmargin : 2*D.epsilon β - (freeDimerPressure K.weights-η) +
      (u^2/2+10*m) + η*Real.log (max 1 ((3*C₀.ordinaryMass)/u)) ≤ -p/2)
    (hpack : ∀ P, Q.planarFatPart P ≠ 0 →
      let S := (vacuumPlanarInputPatch L M true (.inl P)).2.2
      Real.exp ((freeDimerPressure K.weights-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix S K.weights).det‖ ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ))
    (hsize : ∀ P, Q.planarFatPart P ≠ 0 → Real.log (1 + (p/8)⁻¹) ≤ (p/8)*(rgPlanarPatternSize P : ℝ))
    {t : ℝ} (ht : 0 ≤ t) (htp : t ≤ p/8) :
    let base := vacuumPlanarThinBase C₀ u m
    let A (P : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp (t * P.edges.card)) *
      ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    (∀ P, A (.inl P) ≤ firstTreeInputPatternActivity D β (2*base*Real.exp t) ξ (p/4) P) ∧
    (∀ e : VacuumPlanarFreeEdge, A (.inr e) ≤ ENNReal.ofReal (Real.exp t * a * base)) := by
  intro base A
  constructor
  · intro P
    let n := rgPlanarPatternSize P
    have hthin := vacuumPlanarSplitActivity_thin_le_of_gram Q K z u m a hm W B hGram L M P
    have hfat := vacuumPlanarSplitActivity_fat_le_of_packing Q K z u m a p η hm hp W B hGram L M P
      hmargin (hpack P) (hsize P)
    have h₁ : 1 ≤ 1 + ((rgPlanarPatternEdges P).card : ℝ≥0∞) := by simp
    let aT := vacuumPlanarSplitActivity Q K.weights L M B u m a false (.inl P)
    let aF := vacuumPlanarSplitActivity Q K.weights L M B u m a true (.inl P)
    have hT : aT ≤ firstTreeThinPatternActivity D β (2*base) P :=
      (le_mul_of_one_le_right' h₁).trans hthin
    have hF : aF ≤ firstTreeFatPatternActivity D β ξ (p/2) P :=
      (le_mul_of_one_le_right' h₁).trans hfat
    let gain := ENNReal.ofReal (Real.exp (t*n))
    have hT' : gain * firstTreeThinPatternActivity D β (2*base) P ≤
        firstTreeThinPatternActivity D β (2*base*Real.exp t) P := by
      unfold firstTreeThinPatternActivity gain
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [show (2*base*Real.exp t)*rgFermionThinRate D β =
        Real.exp t * ((2*base)*rgFermionThinRate D β) from by ring,
        mul_pow (Real.exp t), ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold base vacuumPlanarThinBase rgFermionThinRate; positivity)
      exact Real.exp_le_exp.mpr (by
        push_cast
        nlinarith [mul_nonneg ht (show (0 : ℝ) ≤ n from Nat.cast_nonneg _)])
    have hF' : gain * firstTreeFatPatternActivity D β ξ (p/2) P ≤
        firstTreeFatPatternActivity D β ξ (p/4) P := by
      unfold firstTreeFatPatternActivity gain
      by_cases h : D.planarFat β ξ P
      · rw [if_pos h, if_pos h, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right htp (show (0 : ℝ) ≤ n from Nat.cast_nonneg _)]
      · simp [h]
    change ENNReal.ofReal (Real.exp (t * (rgPlanarPatternEdges P).card)) * _ ≤ _
    rw [rgPlanarPatternEdges_card, Fintype.sum_bool, add_comm, mul_add, firstTreeInputPatternActivity]
    exact add_le_add ((mul_le_mul_of_nonneg_left hT bot_le).trans hT')
      ((mul_le_mul_of_nonneg_left hF bot_le).trans hF')
  · intro e
    let mass := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c (.inr e)
    have h := vacuumPlanarSplitActivity_free_le_of_gram Q K z u m a hm ha W B hGram L M e
    have hmass : mass ≤ ENNReal.ofReal (a * base) := by
      apply (ENNReal.mul_le_mul_iff_right (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
        (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num)).mp
      calc
        _ = mass * 2 := mul_comm _ _
        _ ≤ ENNReal.ofReal (2 * (a * base)) := h
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    change ENNReal.ofReal (Real.exp (t * (({e.val} : Finset (HexVertex × HexVertex)).card))) *
      mass ≤ _
    rw [Finset.card_singleton, Nat.cast_one, mul_one, mul_assoc, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left hmass bot_le

end TiltedIsing.Impl.RG.Packet3

