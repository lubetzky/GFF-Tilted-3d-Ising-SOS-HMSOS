-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedPriceSeries
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFullUnaryPretrim
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget
import TiltedIsing.Impl.Reference.PositionUndividedRowBudget

/-! # Total ordinary cut prices, including the uncontracted singleton -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem groupedOrdinaryCutPrice_const_unary_le
    (j : ℕ) (a A B Γ : ℝ) (ha : 0 ≤ a) (hΓ : 0 ≤ Γ)
    (haA : a ≤ A/2) (hGram : Γ ≤ (A/2)^2) (M : PlaneInputIndex → ℝ≥0∞)
    (v : SelectedScalarInputWord) :
    (∑' S : FiniteWindowPositiveCut (r := 0) (fun _ => v),
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 (fun _ => v) S) ≤
      envelopeActivity A 1 j M (finiteWindowAllocatedInputIndex Fin.elim0
        (Fin.elim0 : Fin 0 → Fin 1) 0 v) := by
  let R := ((2 : ℝ)^j)⁻¹
  let q := finiteWindowAllocatedInputIndex Fin.elim0 (Fin.elim0 : Fin 0 → Fin 1) 0 v
  let d := ordinaryJetOrder (selectedPlaneDirections ∘ v.2)
  let w := ENNReal.ofReal (1/R^2) * M q * ENNReal.ofReal ((Real.sqrt R)^v.1.val * R^d)
  let K (S : FiniteWindowPositiveCut (r := 0) (fun _ => v)) :=
    finiteWindowGroupedCut (r := 0) (fun _ => v) S
  let F (k : NativePositionRetainedSubset (fun _ : Fin 1 => v.1.val) (fun _ => Prod.fst ∘ v.2)) :=
    ENNReal.ofReal (a^k.degree * Γ^k.pairs)
  have hK : Function.Injective K :=
    nativePositionRetainedSubsetOfSlots_injective (fun _ => v.1.property.1) _
  have hPrice (S : FiniteWindowPositiveCut (r := 0) (fun _ => v)) :
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 (fun _ => v) S ≤
        w * F (K S) := by
    have hCount : (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun k : Fin 1 => v.1.val - ((K S).slots k).card)) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast assignedWickTrees_one_card_le _
    unfold finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_zero, zero_add, inv_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, enorm_one, one_mul, pow_zero, Nat.zero_mul,
      div_one, Nat.sub_zero]
    refine (mul_le_mul' le_rfl (mul_le_mul' hCount le_rfl)).trans_eq ?_
    simp only [one_mul, Nat.mul_zero, pow_zero, div_one]
    change (ENNReal.ofReal (1/R^2) *
      (∏ k : Fin 1, M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k v)) *
      ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, v.1.val) * R^(∑ _ : Fin 1, d))) *
      F (K S) = w * F (K S)
    rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] <;> rfl
  have hq : finiteWindowAllocationDegree (Fin.elim0 : Fin 0 → Fin 1) 0 = 0 :=
    Fintype.card_eq_zero
  have hActivity : envelopeActivity A 1 j M q =
      ENNReal.ofReal (A^v.1.val * (Real.sqrt R)^v.1.val * R^d / R^2) * M q := by
    simp only [q, finiteWindowAllocatedInputIndex, envelopeActivity, hq, d, R, ordinaryJetOrder,
      Function.comp_apply, v.1.property.1, v.1.property.2, zero_le, and_self, ite_true,
      add_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_pow]
    rfl
  calc
    _ ≤ ∑' S, w * F (K S) := ENNReal.tsum_le_tsum hPrice
    _ ≤ w * ENNReal.ofReal (A^v.1.val) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective hK F).trans
        (fullUnary_weight_le (Prod.fst ∘ v.2) a A Γ ha hΓ haA hGram))
    _ = _ := by
      rw [hActivity]
      calc
        _ = ((ENNReal.ofReal (1/R^2) * ENNReal.ofReal ((Real.sqrt R)^v.1.val * R^d)) *
            ENNReal.ofReal (A^v.1.val)) * M q := by dsimp only [w]; ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-- The full grouped order-zero price pays for the uncontracted cut
and the proper unary cuts with the incoming degree reserve. -/
theorem finiteWindowGroupedOrdinaryCutPrice_unary_le
    (j : ℕ) (a A B Γ : ℝ) (ha : 0 ≤ a) (hΓ : 0 ≤ Γ)
    (haA : a ≤ A/2) (hGram : Γ ≤ (A/2)^2) (M : PlaneInputIndex → ℝ≥0∞) :
    (∑' k : FiniteWindowGroupedCutIndex 0,
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 k.1 k.2) ≤
      ∑' q, envelopeActivity A 1 j M q := by
  let e : (Fin 1 → SelectedScalarInputWord) ≃ SelectedScalarInputWord :=
    { toFun := fun p => p 0
      invFun := fun v _ => v
      left_inv := fun p => funext fun k => congrArg p (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  let Q (v : SelectedScalarInputWord) := finiteWindowAllocatedInputIndex
    (Fin.elim0 : Fin 0 → Fin 3) (Fin.elim0 : Fin 0 → Fin 1) 0 v
  have hQ : Function.Injective Q := finiteWindowAllocatedInputIndex_injective _ _ _
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' p : Fin 1 → SelectedScalarInputWord, envelopeActivity A 1 j M (Q (e p)) := by
      apply ENNReal.tsum_le_tsum
      intro p
      conv_lhs => rw [← e.left_inv p]
      exact groupedOrdinaryCutPrice_const_unary_le j a A B Γ ha hΓ haA hGram M (e p)
    _ ≤ _ := by
      rw [e.tsum_eq (fun v : SelectedScalarInputWord => envelopeActivity A 1 j M (Q v))]
      exact ENNReal.tsum_comp_le_tsum_of_injective hQ (envelopeActivity A 1 j M)

/-- A single ordinary word price bounds the complete retained-cut
series. The unary bound includes the uncontracted singleton and
the connected bound is quadratic in the incoming mass. -/
theorem finiteWindowGroupedOrdinaryCutPrice_series_le :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (j : ℕ) (a A B Γ : ℝ)
      (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ)
      (haA : a ≤ A/2) (hGram : Γ ≤ (A/2)^2)
      (hConnected : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞),
      let t := ENNReal.ofReal (2*(B/Γ))
      let x := ∑' q, envelopeActivity A 1 j M q
      t * (2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2) ≤
        x + C * t * (2*x)^2 := by
  obtain ⟨C,hC,H⟩ := finiteWindowGroupedRetainedPrice_series_le
  refine ⟨C,hC,?_⟩
  intro j a A B Γ ha hA hB hΓ haA hGram hConnected M t x hSmall
  have hTail := H (m := 0) (by omega) j a A B Γ 1 ha hB hΓ zero_le_one hConnected M
    (Fin.elim0 : Fin 0 → Fin 3)
  have hSmall' : t * (∑' q, 2 * envelopeActivity A 1 j M q) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.tsum_mul_left]
    exact hSmall
  have hConnected' := hTail hSmall'
  rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  apply add_le_add (finiteWindowGroupedOrdinaryCutPrice_unary_le j a A B Γ ha (zero_le_one.trans hΓ) haA hGram M)
  have hAlloc (n : ℕ) (F : (Fin 0 → Fin (n+2)) → ℝ≥0∞) :
      (∑' b, F b) = F Fin.elim0 := by
    letI : Unique (Fin 0 → Fin (n+2)) :=
      ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
    exact (tsum_fintype F).trans (Fintype.sum_unique F)
  simp only [pow_zero, one_mul, hAlloc] at hConnected'
  rw [ENNReal.tsum_mul_left] at hConnected'
  simp_rw [ENNReal.tsum_sigma']
  exact hConnected'

/-- The kinetic-cut envelope meets the outgoing ratio guard if the
incoming ordinary activity fits a fixed small budget. The chart's
`sqrtDisc` factor cancels from the smallness condition. -/
theorem finiteWindowGroupedOrdinaryCutPrice_kineticGuard_le :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (j : ℕ) (a A B Γ Δ : ℝ)
      (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hΔ : 0 ≤ Δ)
      (haA : a ≤ A/2) (hGram : Γ ≤ (A/2)^2)
      (hConnected : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞) (K : ℝ≥0∞),
      let t := ENNReal.ofReal (2*(B/Γ))
      let x := ∑' q, envelopeActivity A 1 j M q
      t * (2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      K * ((1+C)*x) ≤ ENNReal.ofReal (1/201) →
      (∑' p : Σ r, FiniteWindowGroupedCutIndex r, (ENNReal.ofReal Δ * K) *
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2) ≤
        ENNReal.ofReal (Δ/201) := by
  obtain ⟨C,hC,H⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le
  refine ⟨C,hC,?_⟩
  intro j a A B Γ Δ ha hA hB hΓ hΔ haA hGram hConnected M K t x hSmall hMass
  have hQuad : t * (2*x)^2 ≤ x := by
    calc
      _ = (t * (2*x)) * (2*x) := by rw [pow_two] <;> ac_rfl
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (2*x) := mul_le_mul' hSmall le_rfl
      _ = x := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by finiteness), one_mul]
  have hCut : (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2) ≤ (1+C)*x := by
    refine (H j a A B Γ ha hA hB hΓ haA hGram hConnected M hSmall).trans ?_
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul' le_rfl hQuad)
  rw [ENNReal.tsum_mul_left, mul_assoc, div_eq_mul_inv, ENNReal.ofReal_mul hΔ]
  simpa only [one_div] using mul_le_mul' (le_rfl : ENNReal.ofReal Δ ≤ ENNReal.ofReal Δ)
    ((mul_le_mul' le_rfl hCut).trans hMass)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
