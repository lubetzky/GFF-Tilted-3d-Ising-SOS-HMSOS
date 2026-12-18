-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesAnchoredMoments
import Mathlib.Tactic

/-! # Summable anchored moments of the ordered support lift

Theorem 5.17 [`thm:conditional-renormalized-trees`]. This is an internal conversion of the actual weighted
support norm. It retains the fixed degree weight and the finite number
of ordered presentations, without a range-dependent constant.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
variable [LinearOrder FieldOccurrence]

/-- Positive support-tree weights imply every anchored spatial moment
of the alternating flavor lift is summable. -/
theorem initialEndpoint_orderedMoment_summable
    (K : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm K a c ≠ ⊤)
    (k : ℕ) (α : Fin (k+1) → Fin 4) (r : ℕ) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      ‖initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α x.1)‖ *
        (1 + rgAnchoredTupleLength x)^r) := by
  have ha := a.property
  have hcpos := c.property
  let B : Finset FieldOccurrence → ℝ≥0∞ := fun S =>
    ENNReal.ofReal (‖K S‖ * c.val^S.card * Real.exp (a.val * anchoredTreeLength S))
  let C := ENNReal.ofReal (initialEndpoint_anchoredMomentCost k r a.val / c.val^(k+1))
  let f : (Fin (k+1) → Fin 4) → (Fin (k+1) → ℤ × ℤ) → ℝ≥0∞ := fun γ x =>
    if hx : x 0 = (0,0) then ENNReal.ofReal
      (‖initialEndpoint_orderedSupport K (initialEndpoint_originalTuple γ x)‖ *
        (1 + rgAnchoredTupleLength (⟨x,hx⟩ : RGAnchoredPositionTuple k))^r) else 0
  have hpoint (γ : Fin (k+1) → Fin 4) (x : Fin (k+1) → ℤ × ℤ) :
      f γ x ≤ C * (if Function.Injective (initialEndpoint_originalTuple γ x) ∧ x 0 = (0,0)
        then B (Finset.univ.image (initialEndpoint_originalTuple γ x)) else 0) := by
    by_cases hx : x 0 = (0,0)
    · dsimp only [f]
      rw [dif_pos hx]
      by_cases hi : Function.Injective (initialEndpoint_originalTuple γ x)
      · simp only [hi, hx, and_self, ite_true, initialEndpoint_orderedSupport_norm]
        have hdec : @Finset.image (Fin (k+1)) FieldOccurrence
            (fun a b => LinearOrder.toDecidableEq a b) (initialEndpoint_originalTuple γ x) Finset.univ =
            Finset.univ.image (initialEndpoint_originalTuple γ x) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [hdec]
        have hm := initialEndpoint_anchoredMoment_le k r a.val a.property γ ⟨x,hx⟩
        have hcard : (Finset.univ.image (initialEndpoint_originalTuple γ x)).card = k+1 := by
          rw [Finset.card_image_of_injective _ hi, Finset.card_fin]
        have hc : c.val^(k+1) ≠ 0 := pow_ne_zero _ c.property.ne'
        have hb := mul_le_mul_of_nonneg_left hm
          (norm_nonneg (K (Finset.univ.image (initialEndpoint_originalTuple γ x))))
        have he : ‖K (Finset.univ.image (initialEndpoint_originalTuple γ x))‖ *
            (initialEndpoint_anchoredMomentCost k r a.val * Real.exp
              (a.val * anchoredTreeLength (Finset.univ.image (initialEndpoint_originalTuple γ x)))) =
            (initialEndpoint_anchoredMomentCost k r a.val / c.val^(k+1)) *
              (‖K (Finset.univ.image (initialEndpoint_originalTuple γ x))‖ *
                c.val^(k+1) * Real.exp
                  (a.val * anchoredTreeLength (Finset.univ.image (initialEndpoint_originalTuple γ x)))) := by
          field_simp
        apply (ENNReal.ofReal_le_ofReal (hb.trans_eq he)).trans_eq
        dsimp only [C,B]
        rw [hcard, ENNReal.ofReal_mul (by
          unfold initialEndpoint_anchoredMomentCost
          positivity)]
      · simp [f, hx, hi, initialEndpoint_orderedSupport_repeated K _ hi]
    · simp [f,hx]
  have hsum : (∑' γ, ∑' x, f γ x) ≤
      C * ((2 : ℝ≥0∞)^(k+1) * ((Nat.factorial (k+1) : ℝ≥0∞) *
        (4 * anchoredKernelNorm K a c))) := by
    calc
      _ ≤ ∑' γ : Fin (k+1) → Fin 4, ∑' x : Fin (k+1) → ℤ × ℤ,
          C * (if Function.Injective (initialEndpoint_originalTuple γ x) ∧ x 0 = (0,0)
            then B (Finset.univ.image (initialEndpoint_originalTuple γ x)) else 0) :=
        ENNReal.tsum_le_tsum (fun γ => ENNReal.tsum_le_tsum (hpoint γ))
      _ = C * ∑' γ : Fin (k+1) → Fin 4, ∑' x : Fin (k+1) → ℤ × ℤ,
          if Function.Injective (initialEndpoint_originalTuple γ x) ∧ x 0 = (0,0)
            then B (Finset.univ.image (initialEndpoint_originalTuple γ x)) else 0 := by
        simp only [ENNReal.tsum_mul_left]
      _ ≤ C * ((2 : ℝ≥0∞)^(k+1) *
          ∑' v : Fin (k+1) → FieldOccurrence,
            if Function.Injective v ∧ (v 0).2 = (0,0) then B (Finset.univ.image v) else 0) :=
        mul_le_mul' le_rfl (initialEndpoint_flavor_tsum_le (k+1)
          (fun v => if Function.Injective v ∧ (v 0).2 = (0,0) then B (Finset.univ.image v) else 0))
      _ ≤ C * ((2 : ℝ≥0∞)^(k+1) *
          ((Nat.factorial (k+1) : ℝ≥0∞) * ∑' S : Finset FieldOccurrence,
            if S.card = k+1 then ∑' γ : Fin 4, if (γ,(0,0)) ∈ S then B S else 0 else 0)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (initialEndpoint_positionRoot_tuple_tsum_le k (0,0) B))
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (initialEndpoint_supportRoot_sector_le K a c (0,0) (k+1))))
  have hfin : (∑' γ, ∑' x, f γ x) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ hsum
    dsimp only [C]
    finiteness
  have hα : (∑' x, f α x) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun γ => ∑' x, f γ x) α)
  have hsub : (∑' x : RGAnchoredPositionTuple k, f α x.1) ≠ ⊤ :=
    ne_top_of_le_ne_top hα (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (f α))
  have hs := ENNReal.summable_toReal hsub
  apply hs.congr
  intro x
  dsimp only [f]
  rw [dif_pos x.property, ENNReal.toReal_ofReal]
  exact mul_nonneg (norm_nonneg _) (pow_nonneg
    (add_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => momentumNorm_nonneg _))) r)

end TiltedIsing.Impl.RG
