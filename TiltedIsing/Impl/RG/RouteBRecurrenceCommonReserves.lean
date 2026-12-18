-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InputReserveMonotonicity
import Mathlib.Tactic

/-! # The all-order predecessor estimates at the spatial reserve -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

/-- The genuine Item 5 predecessor estimates retain one pair of
positive spatial weights for every tested source order. The wide
admissibility and paired difference budget can be used at the chosen
weights. -/
theorem packet9_commonPredecessorReserves (D : KernelChart)
    {c₁ cΓ Cz M ρ Cend Cs κWide ℓ θ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs)
    (hWide : 0 < κWide) (hθ : 0 < θ) (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192)
    (hValid : ∀ j, D.sampler.Valid D.shell (j+1)) :
    ∃ κ τ b ε B₀ : ℝ, 0 < κ ∧ 0 < τ ∧ 12 * κ + 12 * τ ≤ κWide ∧
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide ∧
      8 ≤ b ∧ 0 < ε ∧ 1 ≤ B₀ ∧ 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 ∧
      ∀ q : ℕ, ∃ E ET : ℝ, 0 < E ∧ 0 < ET ∧ ∃ S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5PrescribedExpansion.Item5CommonPredecessorBounds
          D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q E ET S ST := by
  let κ₀ := min κWide (θ * κWide)
  have hκ₀ : 0 < κ₀ := lt_min hWide (mul_pos hθ hWide)
  have hκWide : κ₀ ≤ κWide := min_le_left _ _
  obtain ⟨κ, τ, b, ε, B₀, hκ, hτ, hs, hb, hε, hB₀, hdeg, hPred⟩ :=
    Item5PrescribedExpansion.sourceRemainder_commonPredecessors_of_admissible D
      h₁ hΓ hCz hM hρ hCend hCs hκ₀ hℓ₀ hℓ hValid
  have hsqrt : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
  have hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide := by
    refine (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans ?_
    have hs' := hs.trans (show κ₀ ≤ θ*κWide from min_le_right _ _)
    linarith only [hs', hκ, hτ]
  refine ⟨κ, τ, b, ε, B₀, hκ, hτ, hs.trans hκWide, hRate, hb, hε, hB₀, hdeg, ?_⟩
  intro q
  obtain ⟨E, ET, hE, hET, S, ST, hS, hST, h⟩ := hPred q
  refine ⟨E, ET, hE, hET, S, ST, hS, hST, ?_⟩
  intro P Q J F tags δ a₁ η aIn a hδ hδε ha₁ hη hP hQ hPQ hEP hEQ
  have hb₂ : 0 ≤ 2*b := by linarith
  exact h P Q J F tags hδ hδε ha₁ hη
    (P.admissible_of_le_weights hκ₀.le hκWide hb₂ le_rfl hP)
    (Q.admissible_of_le_weights hκ₀.le hκWide hb₂ le_rfl hQ)
    (P.differenceBudget_of_le_weights hκWide hb₂ le_rfl hPQ)
    (P.ordinaryEndpointBudget_of_le_weights hκWide hb₂ le_rfl hEP)
    (Q.ordinaryEndpointBudget_of_le_weights hκWide hb₂ le_rfl hEQ)

/-- Lowering the two spatial weights preserves the common predecessor
contract at the same degree weight, activity cutoff and order-dependent
caps. This permits a smaller pin reserve at higher test orders. -/
theorem packet9_commonPredecessorBounds_of_le_spatialWeights
    {D : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ κ' τ' b ε B₀ E ET S ST : ℝ} {q : ℕ}
    (hκ : κ' ≤ κ) (hτ : τ' ≤ τ) (hb : 0 ≤ b)
    (h : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q E ET S ST) :
    Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ' τ' b ε B₀ q E ET S ST := by
  classical
  have hSeg (keep : List (Option ℕ) → Prop) tags lines edges :
      Item5AddressFamily.allSegmentsWeight D τ' keep tags lines edges ≤
        Item5AddressFamily.allSegmentsWeight D τ keep tags lines edges := by
    unfold Item5AddressFamily.allSegmentsWeight
    split_ifs
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ ?_))
      exact add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    · exact le_rfl
  have hCut (A : Item5AddressFamily) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop) :
      A.cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ' keep) ≤
        A.cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) := by
    exact Finset.sum_le_sum fun _ _ => mul_le_mul_right (hSeg keep _ _ _) _
  have hOrd (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
      (keep : List (Option ℕ) → Prop) (s : ℝ) (hs : 0 ≤ s) :
      Item5OrdinaryRow.mass (fun p => (A p.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ' keep))
        κ' b s s ≤
      Item5OrdinaryRow.mass (fun p => (A p.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep))
        κ b s s := by
    apply ENNReal.tsum_le_tsum
    intro p
    split_ifs
    · exact le_rfl
    · refine mul_le_mul' ?_ (hCut _ _ _)
      unfold Item5OrdinaryRow.weight
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ
        ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))
  have hRow (A : Item5RemainderSlot → Item5AddressFamily)
      (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot q), (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
      (F : Item5Cutoff) (keep : List (Option ℕ) → Prop) (s : ℝ) (hs : 0 ≤ s) (u : Pt)
      (v : Σ r : Item5RelativeSourceSlot q, (A (r.atAnchor 0)).Ix) :
      item5RelativeOccurrenceRow A pull F (Item5AddressFamily.allSegmentsWeight D τ' keep) κ' b s s u v ≤
        item5RelativeOccurrenceRow A pull F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s u v := by
    unfold item5RelativeOccurrenceRow
    dsimp only
    split_ifs
    · refine mul_le_mul' ?_ (mul_le_mul_right (hSeg keep _ _ _) _)
      unfold Item5RelativeSourceSlot.weight
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ
          ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))) (by positivity))
    · exact le_rfl
  intro P Q J F tags δ ordinary η aIn a hδ hδε ho hη hP hQ hPQ hEP hEQ birth j hj hj' old new s T keep t w act O U₀ components U tag
  obtain ⟨hMarked, hChange, hSide, hSmall⟩ :=
    h P Q J F tags hδ hδε ho hη hP hQ hPQ hEP hEQ birth j hj hj' tag
  have hs (k : ℕ) : 0 ≤ infraredScale D.shell k :=
    (div_pos D.shell.dStar.property (by positivity)).le
  refine ⟨hMarked.of_le (hRow _ _ _ _ _ (hs _)) le_rfl, (hOrd _ _ _ _ (hs _)).trans hChange, ?_, hSmall⟩
  intro Z hZ
  obtain ⟨hOrdinary, hSourced⟩ := hSide Z hZ
  exact ⟨(hOrd _ _ _ _ (hs _)).trans hOrdinary,
    hSourced.of_le (hRow _ _ _ _ _ (hs _)) le_rfl⟩

/-- At a fixed degree weight and activity threshold, choose the
spatial weights for a smaller order-dependent pin reserve. -/
theorem packet9_commonPredecessorRates_of_order
    {D : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ θ : ℝ}
    {E ET S ST : ℕ → ℝ}
    (hWide : 0 < κWide) (hθ : 0 < θ) (hκ : 0 < κ) (hτ : 0 < τ) (hb : 0 ≤ b)
    (h : ∀ q, Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q (E q) (ET q) (S q) (ST q)) :
    ∃ κ' τ' : ℝ, 0 < κ' ∧ 0 < τ' ∧ κ' ≤ κ ∧ τ' ≤ τ ∧
      (κ'+τ') * Real.sqrt (Real.sqrt 2) ≤ θ*κWide ∧
      ∀ q, Item5PrescribedExpansion.Item5CommonPredecessorBounds
        D κWide ρ Cend Cz Cs c₁ cΓ M κ' τ' b ε B₀ q (E q) (ET q) (S q) (ST q) := by
  let u := θ*κWide / 4
  have hu : 0 < u := by unfold u; positivity
  let κ' := min κ u
  let τ' := min τ u
  have hκ' : 0 < κ' := lt_min hκ hu
  have hτ' : 0 < τ' := lt_min hτ hu
  have hκle : κ' ≤ κ := min_le_left _ _
  have hτle : τ' ≤ τ := min_le_left _ _
  have hsqrt : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
  refine ⟨κ', τ', hκ', hτ', hκle, hτle, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans ?_
    have huκ : κ' ≤ u := min_le_right _ _
    have huτ : τ' ≤ u := min_le_right _ _
    calc
      (κ'+τ')*2 ≤ u*4 := by linarith only [huκ, huτ]
      _ = θ*κWide := by unfold u; ring
  · intro q
    exact packet9_commonPredecessorBounds_of_le_spatialWeights hκle hτle hb (h q)

end TiltedIsing.Impl.RG.Weak51
end
