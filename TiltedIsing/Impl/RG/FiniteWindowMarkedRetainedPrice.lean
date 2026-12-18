-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedConnectedPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUnaryPrice
import all TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
import Mathlib.Tactic

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Every mark in a singleton tuple stays on its unique input word.
Thus the proper unary price spends the same source weight on both
sides, with the ordered allocation factorial accounted for once. -/
theorem packet9MarkedRetainedPrice_unary_sourceWeight_le
    {m : ℕ} (j : ℕ) (a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hΓ : 0 ≤ Γ) (hδ : 0 ≤ δ)
    (hReserve : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1) :
    (ENNReal.ofReal δ)^m * (∑' k : FiniteWindowGroupedCutIndex 0,
      if 0 < (finiteWindowGroupedCut k.1 k.2).pairs then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc k.1 k.2 else 0) ≤
      (ENNReal.ofReal (16*Γ/A^2) * ENNReal.ofReal (m.factorial : ℝ)) *
        ∑' q, packet9MarkedEnvelopeActivity m A δ j M q := by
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
        ENNReal.ofReal (m.factorial : ℝ) * packet9MarkedEnvelopeActivity m A δ j M (Q v) := by
    have hValid : Even v.1.val ∧ 0 < v.1.val ∧ m ≤ m :=
      ⟨v.1.property.1,v.1.property.2,le_rfl⟩
    have hAct : packet9MarkedEnvelopeActivity m A δ j M (Q v) =
        ENNReal.ofReal (W v * δ^m / m.factorial) * M (Q v) := by
      simp only [Q, finiteWindowAllocatedInputIndex, packet9MarkedEnvelopeActivity, hDegree, ite_eq_left hValid,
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
        ∑' v, packet9MarkedEnvelopeActivity m A δ j M (Q v) := by
      simp_rw [hPrice, ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
      (finiteWindowAllocatedInputIndex_injective col alloc 0) (packet9MarkedEnvelopeActivity m A δ j M))

/-- The uncontracted singleton has one full retained cut per incoming
word. Its ordered sources keep the same degree and factorial. -/
theorem packet9MarkedRetainedPrice_carry_sourceWeight_le
    {m : ℕ} (j : ℕ) (a A B Γ δ : ℝ) (ha : 0 ≤ a) (haA : a ≤ A)
    (hδ : 0 ≤ δ) (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1) :
    (ENNReal.ofReal δ)^m * (∑' p : FiniteWindowGroupedCutIndex 0,
      if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0) ≤
      ENNReal.ofReal (m.factorial : ℝ) * (∑' q, packet9MarkedEnvelopeActivity m A δ j M q) := by
  classical
  let K (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedCut p.1 p.2
  let I := {p : FiniteWindowGroupedCutIndex 0 // (K p).pairs = 0}
  let v (p : I) := p.val.1 0
  let Q (w : SelectedScalarInputWord) :=
    finiteWindowAllocatedInputIndex col alloc 0 w
  let c (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.val.1 p.val.2
  have hInj : Function.Injective v := by
    rintro ⟨⟨p,S⟩,hp⟩ ⟨⟨q,Z⟩,hq⟩ he
    have h : p = q := funext fun i => by rw [Fin.eq_zero i]; exact he
    subst q
    have hSZ : S = Z := by
      apply Subtype.ext
      funext i
      exact ((finiteWindowGroupedCut p S).slots_eq_univ_of_pairs_eq_zero hp i).trans
        ((finiteWindowGroupedCut p Z).slots_eq_univ_of_pairs_eq_zero hq i).symm
    subst Z
    rfl
  have hQ : Function.Injective Q := finiteWindowAllocatedInputIndex_injective _ _ _
  have hRestrict : (∑' p : FiniteWindowGroupedCutIndex 0,
      if (K p).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0) =
      ∑' p : I, c p := by
    symm
    let F (p : FiniteWindowGroupedCutIndex 0) :=
      if (K p).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0
    have hF (p : I) : c p = F p.val := by simp only [F, c, p.property, ite_true]
    simp_rw [hF]
    exact tsum_subtype_eq_of_support_subset (fun p hp => by
      change (K p).pairs = 0
      by_contra h
      exact hp (if_neg h))
  change _ ≤ _
  rw [hRestrict, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (g := fun p => ENNReal.ofReal (m.factorial : ℝ) *
    packet9MarkedEnvelopeActivity m A δ j M (Q (v p))) fun p => ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (hQ.comp hInj)
        (fun q => ENNReal.ofReal (m.factorial : ℝ) * packet9MarkedEnvelopeActivity m A δ j M q))
  let R := ((2 : ℝ)^j)⁻¹
  let h := v p
  let d := ordinaryJetOrder (selectedPlaneDirections ∘ h.2)
  have hPairs : (K p.val).pairs = 0 := p.property
  have hDegree : (K p.val).degree = h.1.val := by
    rw [(K p.val).degree_eq, Fin.sum_univ_one,
      (K p.val).slots_eq_univ_of_pairs_eq_zero hPairs, Finset.card_univ, Fintype.card_fin]
  have hPairs' : (finiteWindowGroupedCut p.val.1 p.val.2).pairs = 0 := hPairs
  have hDegree' : (finiteWindowGroupedCut p.val.1 p.val.2).degree = h.1.val := hDegree
  have hTree : (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i : Fin 1 => (p.val.1 i).1.val-((K p.val).slots i).card)) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast assignedWickTrees_one_card_le _
  have hPrice : c p ≤ ENNReal.ofReal (1/R^2) * M (Q h) *
      ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^(d+m)) * ENNReal.ofReal (a^h.1.val) := by
    unfold c finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_zero, zero_add, inv_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, enorm_one, one_mul, pow_zero, Nat.zero_mul,
      div_one, Nat.sub_zero]
    refine (mul_le_mul' le_rfl (mul_le_mul' hTree le_rfl)).trans_eq ?_
    simp only [one_mul, Nat.mul_zero, pow_zero, div_one, hPairs', hDegree', mul_one]
    change (ENNReal.ofReal (R^m/R^2) *
      (∏ k : Fin 1, M (finiteWindowAllocatedInputIndex col alloc k (p.val.1 k))) *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k : Fin 1, (p.val.1 k).1.val) *
        R^(∑ k : Fin 1, ordinaryJetOrder (selectedPlaneDirections ∘ (p.val.1 k).2)))) *
      ENNReal.ofReal (a^h.1.val) = _
    rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    have hCoef :
        ENNReal.ofReal (R^m/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^d) =
        ENNReal.ofReal (1/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^(d+m)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_add]
      ring
    change (ENNReal.ofReal (R^m/R^2) * M (Q h) *
      ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^d)) * ENNReal.ofReal (a^h.1.val) = _
    rw [mul_right_comm (ENNReal.ofReal (R^m/R^2)),hCoef]
    ac_rfl
  have hWeight : ENNReal.ofReal (a^h.1.val) ≤ ENNReal.ofReal (A^h.1.val) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha haA _)
  have hq : finiteWindowAllocationDegree alloc 0 = m := by
    let e : {s : Fin m // alloc s = 0} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, Subsingleton.elim _ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [finiteWindowAllocationDegree, Fintype.card_fin] using Fintype.card_congr e
  let W := A^h.1.val * (Real.sqrt R)^h.1.val * R^(d+m) / R^2
  have hActivity : packet9MarkedEnvelopeActivity m A δ j M (Q h) =
      ENNReal.ofReal (W * δ^m / m.factorial) * M (Q h) := by
    simp only [Q, finiteWindowAllocatedInputIndex, packet9MarkedEnvelopeActivity, hq, W, d, R, ordinaryJetOrder,
      Function.comp_apply, h.1.property.1, h.1.property.2, le_rfl, and_self, ite_true, mul_pow]
    rfl
  have hFactor : (ENNReal.ofReal δ)^m * ENNReal.ofReal W =
      ENNReal.ofReal (m.factorial : ℝ) * ENNReal.ofReal (W * δ^m / m.factorial) := by
    rw [← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (pow_nonneg hδ _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp <;> ring
  have hA : 0 ≤ A := ha.trans haA
  have hR : 0 < R := by dsimp [R]; positivity
  have hRaw : c p ≤ ENNReal.ofReal W * M (Q h) := by
    refine hPrice.trans ((mul_le_mul' le_rfl hWeight).trans_eq ?_)
    calc
      _ = ((ENNReal.ofReal (1/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^(d+m))) *
            ENNReal.ofReal (A^h.1.val)) * M (Q h) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [W]
        ring
  calc
    (ENNReal.ofReal δ)^m * c p ≤ (ENNReal.ofReal δ)^m * (ENNReal.ofReal W * M (Q h)) :=
      mul_le_mul' le_rfl hRaw
    _ = ENNReal.ofReal (m.factorial : ℝ) * packet9MarkedEnvelopeActivity m A δ j M (Q h) := by
      rw [← mul_assoc, hFactor, mul_assoc, hActivity]

/-- The retained cut price is summable before the ordered allocation, the
cutoff and either ratio is chosen. The unary order includes the full
uncontracted carry and the connected estimate allows every source order. -/
theorem packet9MarkedRetainedPrice_series_lt_top
    {m : ℕ} (j : ℕ) (a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 < δ)
    (hUnary : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2) (hConnected : a + 4*Real.sqrt Γ ≤ A)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) :
    let E := ∑' q, packet9MarkedEnvelopeActivity m A δ j M q
    let t := ENNReal.ofReal (2*(B/Γ))
    E < ⊤ → t * E ≤ (2 : ℝ≥0∞)⁻¹ →
    (∑' p : Σ r : ℕ, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r,
      finiteWindowGroupedRetainedPrice j a B Γ M col p.2.1 p.2.2.1 p.2.2.2) < ⊤ := by
  intro E t hE hSmall
  have hδ₀ : (ENNReal.ofReal δ)^m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne'
  have hUnaryFin (alloc : Fin m → Fin 1) :
      (∑' p : FiniteWindowGroupedCutIndex 0, finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2) < ⊤ := by
    let price (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2
    let n (p : FiniteWindowGroupedCutIndex 0) := (finiteWindowGroupedCut p.1 p.2).pairs
    let carry (p : FiniteWindowGroupedCutIndex 0) := if n p = 0 then price p else 0
    let contract (p : FiniteWindowGroupedCutIndex 0) := if 0 < n p then price p else 0
    have hSplit (p : FiniteWindowGroupedCutIndex 0) : price p = carry p + contract p := by
      rcases Nat.eq_zero_or_pos (n p) with h | h
      · simp [carry,contract,h]
      · simp [carry,contract,h,h.ne']
    have hCarry := packet9MarkedRetainedPrice_carry_sourceWeight_le j a A B Γ δ
      ha (by linarith) hδ.le M col alloc
    have hContract := packet9MarkedRetainedPrice_unary_sourceWeight_le j a A B Γ δ
      ha hA (zero_le_one.trans hΓ) hδ.le hUnary hGram M col alloc
    have hCarryFin : (∑' p, carry p) < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
      (hCarry.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)).ne hδ₀
    have hContractFin : (∑' p, contract p) < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
      (hContract.trans_lt (ENNReal.mul_lt_top (by finiteness) hE)).ne hδ₀
    change (∑' p, price p) < ⊤
    simp_rw [hSplit, ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hCarryFin,hContractFin⟩
  obtain ⟨C,hC,HC⟩ := packet9MarkedRetainedPrice_connected_series_le m
  have hTail := HC j a A B Γ δ ha hB hΓ hδ.le hConnected M col hSmall
  have hTop : C * ENNReal.ofReal (m.factorial : ℝ) * t * E^2 < ⊤ := by finiteness
  have hTailFin := ENNReal.lt_top_of_mul_ne_top_right (hTail.trans_lt hTop).ne hδ₀
  rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
  · rw [ENNReal.tsum_prod', tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun alloc _ => hUnaryFin alloc
  · simpa only [ENNReal.tsum_prod',ENNReal.tsum_sigma',FiniteWindowGroupedCutIndex] using hTailFin

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
