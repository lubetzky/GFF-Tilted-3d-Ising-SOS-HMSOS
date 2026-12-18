-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUnaryPrice

/-! # Proper unary prices in the weighted marked sectors -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Every mark in a singleton tuple stays on its unique input word.
Thus the proper unary price spends the same source weight on both
sides, with the ordered allocation factorial accounted for once. -/
theorem finiteWindowGroupedRetainedPrice_properUnary_sourceWeight_le
    {m : ℕ} (hm : m ≤ 2) (j : ℕ) (a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hΓ : 0 ≤ Γ) (hδ : 0 ≤ δ)
    (hReserve : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1) :
    (ENNReal.ofReal δ)^m * (∑' k : FiniteWindowGroupedCutIndex 0,
      if 0 < (finiteWindowGroupedCut k.1 k.2).pairs then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc k.1 k.2 else 0) ≤
      (ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (m.factorial : ℝ)) *
        ∑' q, envelopeActivity A δ j M q := by
  let R := ((2 : ℝ)^j)⁻¹
  let Q (v : SelectedScalarInputWord) := finiteWindowAllocatedInputIndex col alloc 0 v
  let W (v : SelectedScalarInputWord) := (A * Real.sqrt R)^v.1.val *
    R^(ordinaryJetOrder (selectedPlaneDirections ∘ v.2) + m) / R^2
  let x (v : SelectedScalarInputWord) := ENNReal.ofReal (W v) * M (Q v)
  let h := finiteWindowGroupedRetainedPrice_properUnary_le j a A B Γ ha hA hΓ
    hReserve hGram M col alloc
  have hDegree : finiteWindowAllocationDegree alloc 0 = m := by
    let e : {s : Fin m // alloc s = 0} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, Subsingleton.elim _ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [finiteWindowAllocationDegree, Fintype.card_fin] using Fintype.card_congr e
  have hPrice (v : SelectedScalarInputWord) :
      (ENNReal.ofReal δ)^m * x v =
        ENNReal.ofReal (m.factorial : ℝ) * envelopeActivity A δ j M (Q v) := by
    have hValid : Even v.1.val ∧ 0 < v.1.val ∧ m ≤ 2 :=
      ⟨v.1.property.1,v.1.property.2,hm⟩
    have hAct : envelopeActivity A δ j M (Q v) =
        ENNReal.ofReal (W v * δ^m / m.factorial) * M (Q v) := by
      simp only [Q, finiteWindowAllocatedInputIndex, envelopeActivity, hDegree, ite_eq_left hValid,
        W, R, ordinaryJetOrder, Function.comp_apply] <;> rfl
    have hFactor : (ENNReal.ofReal δ)^m * ENNReal.ofReal (W v) =
        ENNReal.ofReal (m.factorial : ℝ) * ENNReal.ofReal (W v * δ^m / m.factorial) := by
      rw [← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (pow_nonneg hδ _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    simp only [x, hAct, ← mul_assoc, hFactor]
  calc
    _ ≤ (ENNReal.ofReal δ)^m * (ENNReal.ofReal (16*Γ/A^2) * ∑' v, x v) := by
      apply mul_le_mul' le_rfl
      simpa only [x, W, Q, R, mul_pow] using h
    _ = ENNReal.ofReal (16*Γ/A^2) * ∑' v, (ENNReal.ofReal δ)^m * x v := by
      rw [ENNReal.tsum_mul_left, mul_left_comm]
    _ = (ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (m.factorial : ℝ)) *
        ∑' v, envelopeActivity A δ j M (Q v) := by
      simp_rw [hPrice, ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
      (finiteWindowAllocatedInputIndex_injective col alloc 0) (envelopeActivity A δ j M))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
