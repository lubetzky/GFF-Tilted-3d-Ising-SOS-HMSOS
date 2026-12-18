-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUnaryPrice
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget

/-! # One-child retained-cut prices at arbitrary source length -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The unique cut with no contractions keeps the incoming engineering
price at every source order. -/
theorem packet9RouteB_groupedUnary_uncontracted_le
    {m : ℕ} (j : ℕ) (a A B Γ : ℝ) (ha : 0 ≤ a) (haA : a ≤ A)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1) :
    let R := ((2 : ℝ)^j)⁻¹
    (∑' p : FiniteWindowGroupedCutIndex 0,
      if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0) ≤
      ∑' v : SelectedScalarInputWord,
        ENNReal.ofReal (A^v.1.val * (Real.sqrt R)^v.1.val *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ v.2)+m)/R^2) *
          M (finiteWindowAllocatedInputIndex col alloc 0 v) := by
  classical
  intro R
  let K (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedCut p.1 p.2
  let I := {p : FiniteWindowGroupedCutIndex 0 // (K p).pairs = 0}
  let v (p : I) := p.val.1 0
  let Q (w : SelectedScalarInputWord) := finiteWindowAllocatedInputIndex col alloc 0 w
  let cost (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.val.1 p.val.2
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
  have hRestrict : (∑' p : FiniteWindowGroupedCutIndex 0,
      if (K p).pairs = 0 then finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0) =
      ∑' p : I, cost p := by
    symm
    let F (p : FiniteWindowGroupedCutIndex 0) :=
      if (K p).pairs = 0 then finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0
    have hF (p : I) : cost p = F p.val := by simp only [F, cost, p.property, ite_true]
    simp_rw [hF]
    exact tsum_subtype_eq_of_support_subset (fun p hp => by
      change (K p).pairs = 0
      by_contra h
      exact hp (ite_eq_right h))
  let E (v : SelectedScalarInputWord) :=
    ENNReal.ofReal (A^v.1.val * (Real.sqrt R)^v.1.val *
      R^(ordinaryJetOrder (selectedPlaneDirections ∘ v.2)+m)/R^2) * M (Q v)
  change _ ≤ ∑' v, E v
  rw [hRestrict]
  refine (ENNReal.tsum_le_tsum (g := fun p => E (v p)) fun p => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective hInj E)
  let w := v p
  let d := ordinaryJetOrder (selectedPlaneDirections ∘ w.2)
  have hPairs : (finiteWindowGroupedCut p.val.1 p.val.2).pairs = 0 := p.property
  have hDegree : (finiteWindowGroupedCut p.val.1 p.val.2).degree = w.1.val := by
    rw [(K p.val).degree_eq, Fin.sum_univ_one,
      (K p.val).slots_eq_univ_of_pairs_eq_zero hPairs, Finset.card_univ, Fintype.card_fin]
  have hTree : (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i : Fin 1 => (p.val.1 i).1.val-((K p.val).slots i).card)) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast assignedWickTrees_one_card_le _
  have hCost : cost p ≤ ENNReal.ofReal (R^m/R^2) * M (Q w) *
      ENNReal.ofReal ((Real.sqrt R)^w.1.val * R^d) * ENNReal.ofReal (a^w.1.val) := by
    unfold cost finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_zero, zero_add, inv_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, enorm_one, one_mul, pow_zero, Nat.zero_mul,
      div_one, Nat.sub_zero]
    refine (mul_le_mul' le_rfl (mul_le_mul' hTree le_rfl)).trans_eq ?_
    simp only [one_mul, Nat.mul_zero, pow_zero, hPairs, hDegree, mul_one]
    rw [div_one]
    change ENNReal.ofReal (R^m/R^2) *
        (∏ k : Fin 1, M (finiteWindowAllocatedInputIndex col alloc k (p.val.1 k))) *
        ENNReal.ofReal ((Real.sqrt R)^(∑ k : Fin 1, (p.val.1 k).1.val) *
          R^(∑ k : Fin 1, ordinaryJetOrder (selectedPlaneDirections ∘ (p.val.1 k).2))) *
        ENNReal.ofReal (a^w.1.val) = _
    rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] <;> rfl
  have hWeight : ENNReal.ofReal (a^w.1.val) ≤ ENNReal.ofReal (A^w.1.val) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha haA _)
  refine hCost.trans ((mul_le_mul' le_rfl hWeight).trans_eq ?_)
  have hA : 0 ≤ A := ha.trans haA
  have hR : 0 < R := by dsimp [R]; positivity
  calc
    _ = ((ENNReal.ofReal (R^m/R^2) * ENNReal.ofReal ((Real.sqrt R)^w.1.val * R^d)) *
        ENNReal.ofReal (A^w.1.val)) * M (Q w) := by ac_rfl
    _ = E w := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      unfold E
      congr 2
      dsimp [d]
      rw [pow_add]
      ring

/-- Proper unary cuts and the unchanged input word together have at
most twice the incoming activity at the larger field price. -/
theorem packet9RouteB_groupedUnaryPrice_series_le
    {m M : ℕ} (hm : m ≤ M) (j : ℕ) (κ a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hΓ : 0 ≤ Γ) (hδ : 0 ≤ δ)
    (hReserve : a+A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
      ∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U f l β c).variation
    let alloc : Fin m → Fin 1 := fun _ => 0
    ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
      (∑' p : FiniteWindowGroupedCutIndex 0,
        finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p.1 p.2) ≤
      2 * ∑' q, boundedSourceInputActivity M κ A δ j U q := by
  intro mass alloc
  let R := ((2 : ℝ)^j)⁻¹
  let price (p : FiniteWindowGroupedCutIndex 0) :=
    finiteWindowGroupedRetainedPrice j a B Γ mass col alloc p.1 p.2
  let K (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedCut p.1 p.2
  let Q (v : SelectedScalarInputWord) := finiteWindowAllocatedInputIndex col alloc 0 v
  let E (v : SelectedScalarInputWord) :=
    ENNReal.ofReal (A^v.1.val * (Real.sqrt R)^v.1.val *
      R^(ordinaryJetOrder (selectedPlaneDirections ∘ v.2)+m)/R^2) * mass (Q v)
  have haA : a ≤ A := by linarith
  have hZero := packet9RouteB_groupedUnary_uncontracted_le j a A B Γ ha haA mass col alloc
  have hProper := finiteWindowGroupedRetainedPrice_properUnary_le
    j a A B Γ ha hA hΓ hReserve hGram mass col alloc
  have hFactor : ENNReal.ofReal (16*Γ/A^2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hA)).2 (by nlinarith))
  have hSplit (p : FiniteWindowGroupedCutIndex 0) :
      price p = (if (K p).pairs = 0 then price p else 0) +
        (if 0 < (K p).pairs then price p else 0) := by
    by_cases hp : (K p).pairs = 0
    · simp [hp]
    · simp [hp, Nat.pos_of_ne_zero hp]
  have hSum : (∑' p, price p) ≤ 2 * ∑' v, E v := by
    rw [tsum_congr hSplit, ENNReal.tsum_add, two_mul]
    exact add_le_add hZero (hProper.trans ((mul_le_mul' hFactor le_rfl).trans_eq (one_mul _)))
  have hCard : finiteWindowAllocationDegree alloc 0 = m := by
    let e : {l : Fin m // alloc l = 0} ≃ Fin m :=
      ⟨Subtype.val, fun l => ⟨l,rfl⟩, fun l => Subtype.eta _ _, fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin m)
  have hAct (v : SelectedScalarInputWord) :
      ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) * E v = boundedSourceInputActivity M κ A δ j U (Q v) := by
    have hGood : Even v.1.val ∧ 0 < v.1.val ∧ finiteWindowAllocationDegree alloc 0 ≤ M :=
      ⟨v.1.property.1,v.1.property.2,hCard.trans_le hm⟩
    let c := A^v.1.val * (Real.sqrt R)^v.1.val *
      R^(ordinaryJetOrder (selectedPlaneDirections ∘ v.2)+m)/R^2
    let b := (((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)))
    have hb : b = ENNReal.ofReal (δ^m / (m.factorial : ℝ)) := by
      unfold b
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hδ]
    have hActivity :
        boundedSourceInputActivity M κ A δ j U (Q v) =
          ENNReal.ofReal (c * δ^m / m.factorial) * mass (Q v) := by
      unfold boundedSourceInputActivity
      change (if Even v.1.val ∧ 0 < v.1.val ∧ finiteWindowAllocationDegree alloc 0 ≤ M then _ else 0) = _
      rw [ite_eq_left hGood]
      dsimp only [mass, Q, finiteWindowAllocatedInputIndex]
      simp only [hCard, c, ordinaryJetOrder, Function.comp_apply, mul_pow]
      rfl
    rw [hActivity]
    change b * (ENNReal.ofReal c * mass (Q v)) = _
    rw [← mul_assoc, hb, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  refine (mul_le_mul' le_rfl hSum).trans ?_
  change ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) * (2 * ∑' v, E v) ≤ _
  rw [mul_left_comm, ← ENNReal.tsum_mul_left]
  simp_rw [hAct]
  exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
    (finiteWindowAllocatedInputIndex_injective col alloc 0) _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
