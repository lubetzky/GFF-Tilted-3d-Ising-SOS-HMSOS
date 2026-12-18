-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthArityCount

import Mathlib.Tactic

/-! # The canonical arity count of an ordinary selected-child birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel
  (emptyChildLabelMass emptyBirthPredecessorRows emptyBirthSelectedLabelMass)

private theorem selectedColorFactor_sum {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {b s c₁ cΓ : ℝ} {ζ : ℂ} (hb : 0 < b) (hs : 0 < s)
    (hζ : ζ ≠ 0) :
    let owner : Fin ([] : SourceWord).length → Fin (r + 1) := fun i => i.elim0
    let W := b ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2)
    let C := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
      ((cΓ * s) ^ (d.pairs - r) * (c₁ / s) ^ r) *
      (∏ i, (sineBranchDegreeWeight b s (d.family.words i).length)⁻¹) *
      ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖
    (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
      ENNReal.ofReal (item5InheritedColorFactor d [] owner b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)) =
      ∑ _ : ChannelIx d.family,
        (ENNReal.ofReal W * (d.external.factorial : ENNReal)⁻¹) * ENNReal.ofReal C := by
  intro owner W C
  have hζ₀ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hpaired (x : ℝ) : ‖ζ‖ * (x / ‖ζ‖) = x := by field_simp
  have hexp (n : ℕ) : -engineeringDimension n 0 = (n : ℝ) / 2 - 2 := by
    unfold engineeringDimension
    push_cast
    ring
  have hw : 0 ≤ W := by unfold W; positivity
  have hR : 0 < (d.external.factorial : ℝ) := by positivity
  let E := (d.external.factorial : ENNReal)
  let T := (ENNReal.ofReal W * E⁻¹) * ENNReal.ofReal C
  have hdegree (n : ℕ) :
      b ^ n / (n.factorial : ℝ) * s ^ ((n : ℝ) / 2 - 2) = sineBranchDegreeWeight b s n := by
    unfold sineBranchDegreeWeight
    ring
  have he : item5InheritedColorFactor d [] owner b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ =
      (d.external.factorial : ℝ)⁻¹ * ((W * (d.external.factorial : ℝ)⁻¹) * C) := by
    unfold item5InheritedColorFactor
    dsimp only
    simp only [item5AllocationSlots, List.length_nil, List.finRange_zero, List.filterMap_nil,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Finset.prod_const_one,
      mul_one, hexp, hpaired, hdegree]
    unfold W C
    ring
  have hc : ENNReal.ofReal (item5InheritedColorFactor d [] owner b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ) =
      E⁻¹ * T := by
    rw [he, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
      ENNReal.ofReal_mul (mul_nonneg hw (inv_nonneg.mpr hR.le)),
      ENNReal.ofReal_mul hw, ENNReal.ofReal_inv_of_pos hR, ENNReal.ofReal_natCast]
  let total := ∑ _ : ChannelIx d.family, T
  have hne : E ≠ 0 := by unfold E; exact_mod_cast Nat.factorial_ne_zero d.external
  have htop : E ≠ ⊤ := by simp [E]
  calc
    _ = ∑ _ : Equiv.Perm (Fin d.external), E⁻¹ * total := by
      apply Finset.sum_congr rfl
      intro _ _
      simp only [hc, total, Finset.mul_sum]
    _ = E * (E⁻¹ * total) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = total := by rw [← mul_assoc, ENNReal.mul_inv_cancel hne htop, one_mul]

/-- At fixed branching arity the complete original selected-child
placements are bounded by the counted child arrays. Each summand
has one changed child, and assigns the required tag to one child.
The allowance in the color count pays for the selected child's
ratio change. -/
theorem ordinaryBirthSelectedPlacementMass_le_of_labelMass
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j r : ℕ)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) ((P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)).paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : (17 / 16 : ℝ) *
      (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
    let H : Hist (j + 1) := fun i => X.history i.val
    let K : Hist (j + 1) := fun i => Y.history i.val
    let s := infraredScale D.shell (j + 1)
    let I := Fin (r + 2)
    let S := Item5CenteredState.selection D (j + 1) []
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : I) (ts : List (Option ℕ)) := i = p → select ts
    let V (k i : I) := if i < k then Y else X
    let A (k p i : I) (c : Item5InputComponent) :=
      if i = k then emptyBirthSelectedLabelMass X H K F κ τ b (M * s) (keep p i) c
      else emptyChildLabelMass (V k i) (V k i) j F κ τ b (M * s) (keep p i) (i + 1) i c
    let B (k p i : I) (n : ℕ) (l : Fin (n + 2) → JetLeg) := ∑ c ∈ S, A k p i c n l
    ‖ζ‖ ≤ ‖1 + KernelChart.z H‖ → ‖ζ‖ ≤ ‖1 + KernelChart.z K‖ →
    (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z H‖ → (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z K‖ →
    ‖1 + KernelChart.z H‖ ≤ 97 / 96 →
    (∀ p k, Item5OrdinaryRow.mass (emptyBirthPredecessorRows X (j + 1) F τ (keep p k))
      κ b s s < ⊤) →
    (∀ k p i, Item5OrdinaryRow.mass
      ((V k i).inheritedOrdinaryRegularRows (V k i) (j + 1) F τ (keep p i) (i + 1) i) κ b s s < ⊤) →
    (D.loc = .taylor → ∀ k p i, Item5OrdinaryRow.mass
      (fun v => (V k i).inheritedTaylorChild (V k i) (j + 1) F τ (keep p i) (i + 1) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ k p i, (∑' n, ∑ l, B k p i n l) < ⊤) →
    P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b select ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
        ∑ k : I, ∑ p : I, ∏ i, ∑' n, ∑ l, B k p i n l := by
  intro X Y H K s I S select keep V A B hζH hζK hH hK hmax hmark hreg htay hfinite
  let t := infraredScale D.shell (j + 2)
  let Color := JetKernelOneStepColorDatum (r + 2)
  let Components := Finset.univ.pi (fun _ : I => S)
  let owner : Fin ([] : SourceWord).length → I := fun i => i.elim0
  let coef (d : Color) := ENNReal.ofReal (item5InheritedColorFactor (r := r + 1) d [] owner b s
    (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)
  let pref (d : Color) := ∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family, coef d
  let allowance (d : Color) (i : I) := ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2))
  let label (d : Color) (k p i : I) (c : Item5InputComponent) :=
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A k p i c (d.degree i) l else 0
  let bcolor (d : Color) (k p : I) := ∏ i, allowance d i *
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B k p i (d.degree i) l else 0
  let N (d : Color) := ENNReal.ofReal (b ^ d.external * t ^ ((d.external : ℝ) / 2 - 2)) *
    (d.external.factorial : ENNReal)⁻¹
  let Z (d : Color) :=
    {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt //
      (z (Fin.natAdd (d.pairs + d.pairs)
        ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩)).2 = 0}
  let C (d : Color) :=
    ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
      ((cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)) *
      (∏ i, (sineBranchDegreeWeight b s (d.family.words i).length)⁻¹) *
      ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖
  let row (d : Color) (h : ChannelIx d.family) (c : (i : I) → i ∈ Finset.univ → Item5InputComponent)
      (k : I) (z : Z d) :=
    ordinaryBirthSelectedPlacedRow X Y j r κ τ F select d (fun i => c i (Finset.mem_univ i)) k h z.val
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hζ₀ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hcoef (d : Color) :
      pref d = ∑ _ : ChannelIx d.family, N d * ENNReal.ofReal (C d) := by
    unfold N
    rw [ht]
    exact selectedColorFactor_sum d hb hs hζ
  have hpoint (d : Color) (h : ChannelIx d.family)
      (c : (i : I) → i ∈ Finset.univ → Item5InputComponent) (hc : c ∈ Components) (k : I) :
      (∑' z : Z d, N d * row d h c k z) ≤
      (N d * ENNReal.ofReal (C d)) * ∑ p, ∏ i, allowance d i * label d k p i (c i (Finset.mem_univ i)) := by
    have hsel (i : I) := Finset.mem_pi.mp hc i (Finset.mem_univ i)
    have he := ordinaryBirthSelectedPlacedRow_labels_le_of_shell P.toPrimitive Q.toPrimitive j r hκ hτ
      hb h₁ hΓ.le hM hg d (fun i => c i (Finset.mem_univ i)) hsel k F tags tag ζ hζ hζH hζK hH hK hmax
      (fun p => hmark p k) (hreg k) (fun hd => htay hd k) h
    rw [ENNReal.tsum_mul_left]
    have hh := mul_le_mul_right he (N d)
    exact hh.trans_eq (mul_assoc _ _ _).symm
  have hcomponents (d : Color) (k p : I) :
      (∑ c ∈ Components, ∏ i, allowance d i * label d k p i (c i (Finset.mem_univ i))) =
        bcolor d k p := by
    let g (i : I) (c : Item5InputComponent) := allowance d i * label d k p i c
    unfold Components
    rw [Finset.sum_univ_pi]
    change (∑ c ∈ Fintype.piFinset (fun _ : I => S), ∏ i, g i (c i)) = _
    rw [← Finset.prod_univ_sum]
    apply Finset.prod_congr rfl
    intro i _
    unfold g
    rw [← Finset.mul_sum]
    congr 1
    unfold label
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : jetKernelOneStepWordColorMask (d.color i) l <;> simp [hl, B]
  have hsum : P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b select ≤
      ∑' d : Color, pref d * ∑ k : I, ∑ p : I, bcolor d k p := by
    unfold ordinaryBirthSelectedPlacementMass
    apply ENNReal.tsum_le_tsum
    intro d
    calc
      _ = ∑ h : ChannelIx d.family, ∑ c ∈ Components, ∑ k : I, ∑' z : Z d, N d * row d h c k z := by
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro k _
        apply tsum_congr
        intro z
        exact mul_assoc _ _ _
      _ ≤ _ := by
        rw [hcoef, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro h _
        refine (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun k _ => hpoint d h c hc k).trans_eq ?_
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => hcomponents d k p
  refine hsum.trans ?_
  let price := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
    (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
  calc
    _ = ∑' d : Color, ∑ k : I, ∑ p : I, pref d * bcolor d k p := by
      apply tsum_congr
      intro d
      simp only [Finset.mul_sum]
    _ = ∑ k : I, ∑ p : I, ∑' d : Color, pref d * bcolor d k p := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_congr rfl fun k _ =>
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ price * ∑ k : I, ∑ p : I, ∏ i, ∑' n, ∑ l, B k p i n l := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      have hratio : (c₁ / ‖ζ‖) / (cΓ / ‖ζ‖) = c₁ / cΓ := by field_simp
      have hc := item5_rootedBirth_arity_le_of_labelMass (r := r + 1) (by omega)
        [] owner ζ hb hs (div_nonneg h₁ hζ₀.le) (div_pos hΓ hζ₀) hζ (by norm_num) hreserve
        (B k p) (hfinite k p)
      have halloc : item5InheritedAllocationFactor ([] : SourceWord) owner = 1 := by
        simp [item5InheritedAllocationFactor, item5AllocationSlots]
      simpa only [hratio, halloc, ENNReal.ofReal_one, one_mul, Nat.add_assoc] using hc

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
