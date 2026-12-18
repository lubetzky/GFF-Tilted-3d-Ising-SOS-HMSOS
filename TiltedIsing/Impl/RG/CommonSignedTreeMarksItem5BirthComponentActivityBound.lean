-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthComponentActivity

import Mathlib.Tactic

/-! # Activity bounds for the birth component sum at arbitrary arity -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent (birthLocalSize)

/-- Price one aggregate child activity using its allocation length, its
ordered side and its tag flag. The statement is uniform in the finite
sibling index and applies to both scalar and field-bearing rows. -/
theorem birthChildComponentCap_sum_le_activity_of_history
    {D : KernelChart} {n : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    (tags : Set (Option ℕ)) {κ τ b M Cs a δ q G B₀ B : ℝ}
    (hb : 1 ≤ b) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hG : 0 ≤ G) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (k i : Fin n) (l : ℕ) (z : Bool) :
    let t := j + 1
    let s := infraredScale D.shell t
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let ordinary (tag : Bool) := if tag then q else δ
    let activity (tag : Bool) := if tag then q else 1
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let C := (Item5InputComponent.all.card : ℝ) * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
    let V := max (C + 18 * B₀) (18 * B + inheritedSingletonConstant b 1)
    U * δ ≤ 1 → birthLocalSize H K ≤ a →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ‖1 + (Z.history t).2‖ ≤ 2) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      keep flag [some t] → max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ ordinary flag) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep flag)) κ b s s ≤
        ENNReal.ofReal (B₀ * ordinary flag)) →
    (∑ c ∈ Item5InputComponent.all, birthChildComponentCap X Y j F κ τ b (M * s)
      (Cs * G) (a * G) M (keep z) k i c l (ENNReal.ofReal (activity z * G ^ l * B))) ≤
      if i = k then ENNReal.ofReal (a * activity z * G ^ l * V)
      else if l = 0 then ENNReal.ofReal (U * ordinary z)
      else ENNReal.ofReal (activity z * G ^ l * (B + inheritedSingletonConstant b Cs)) := by
  intro t s H K keep ordinary activity U C V hUδ hchange hnorm hlocal hOrd
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hδ₁ : δ ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hδ : δ ≤ U * δ).trans hUδ
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hVempty : C + 18 * B₀ ≤ V := le_max_left _ _
  have hVpositive : 18 * B + inheritedSingletonConstant b 1 ≤ V := le_max_right _ _
  have hact (z : Bool) : 0 ≤ activity z := by cases z <;> simp [activity, hq]
  have hord (z : Bool) : 0 ≤ ordinary z := by cases z <;> simp [ordinary, hq, hδ]
  have hnotempty : ¬ keep true [] := by simp [keep]
  let Z := if i < k then Y else X
  have hZ : Z = X ∨ Z = Y := by unfold Z; split <;> simp
  have hZ₁ : max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ 1 :=
    (hlocal Z hZ false (by simp [keep])).trans hδ₁
  have harray := birthChildComponentCap_sum_le_of_history X Y j F κ τ b M (Cs * G) (a * G)
    a (ordinary z) hb hM (keep z) k i (l) (ENNReal.ofReal (B₀ * ordinary z))
    (ENNReal.ofReal (activity z * G ^ l * B)) ENNReal.ofReal_lt_top
    (hnorm X (Or.inl rfl)) (hnorm Z hZ) hchange hZ₁ (hlocal Z hZ z) (fun _ => hOrd Z hZ z)
  refine harray.trans ?_
  have hmarkPrice : ENNReal.ofReal (18 * a) * ENNReal.ofReal (B₀ * ordinary z) =
      ENNReal.ofReal (a * ordinary z * (18 * B₀)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hlocalPrice (e R : ℝ) :
      inheritedSingletonConstant b (e * R) = R * inheritedSingletonConstant b e := by
    unfold inheritedSingletonConstant
    ring
  by_cases hl : l = 0
  · rw [ite_eq_left hl]
    by_cases hi : i = k
    · rw [ite_eq_left hi, ite_eq_left hi, hmarkPrice, hl, pow_zero, mul_one]
      cases z with
      | false =>
        simp only [keep, Bool.false_eq_true, false_implies, ite_true, ordinary, activity, ite_false, mul_one]
        change ENNReal.ofReal (C * a) + ENNReal.ofReal (a * δ * (18 * B₀)) ≤ _
        rw [← ENNReal.ofReal_add (mul_nonneg hC₀ ha) (by positivity), mul_comm C a, mul_assoc a δ,
          ← mul_add]
        apply ENNReal.ofReal_le_ofReal
        calc
          a * (C + δ * (18 * B₀)) ≤ a * (C + 18 * B₀) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left
              (by positivity : 0 ≤ 18 * B₀) hδ₁)) ha
          _ ≤ a * V := mul_le_mul_of_nonneg_left hVempty ha
      | true =>
        simp only [hnotempty, ite_false, zero_add, activity, ordinary, ite_true]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left hC₀).trans hVempty) (mul_nonneg ha hq))
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_left hl]
      have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
      apply le_trans (b := ENNReal.ofReal (B₀ * ordinary z) +
        ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * ordinary z))
      · apply add_le_add le_rfl
        split <;> first | exact le_rfl | exact zero_le
      · rw [← ENNReal.ofReal_add (mul_nonneg hB₀ (hord z)) (mul_nonneg hC (hord z)), ← add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (hord z))
  · rw [ite_eq_right hl]
    by_cases hi : i = k
    · rw [ite_eq_left hi, ite_eq_left hi]
      have hp : ENNReal.ofReal (18 * a) * ENNReal.ofReal (activity z * G ^ l * B) =
          ENNReal.ofReal (a * activity z * G ^ l * (18 * B)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      have hcost : (if l = 1 ∧ keep z [] then ENNReal.ofReal (inheritedSingletonConstant b (a * G)) else 0) ≤
          ENNReal.ofReal (a * activity z * G ^ l * inheritedSingletonConstant b 1) := by
        split
        · rename_i he
          cases z with
          | false =>
            rw [he.1, pow_one, show activity false = 1 from rfl, mul_one]
            apply le_of_eq (congrArg ENNReal.ofReal ?_)
            unfold inheritedSingletonConstant
            ring
          | true => exact (hnotempty he.2).elim
        · exact zero_le
      have hn := mul_nonneg (mul_nonneg ha (hact z)) (pow_nonneg hG (l))
      calc
        _ ≤ ENNReal.ofReal (a * activity z * G ^ l * (18 * B)) +
            ENNReal.ofReal (a * activity z * G ^ l * inheritedSingletonConstant b 1) := by
          apply add_le_add hp.le
          by_cases he : l = 1 ∧ keep z []
          · rw [ite_eq_left he] at hcost ⊢
            exact hcost
          · rw [ite_eq_right he]
            exact zero_le
        _ ≤ _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg hn (by positivity))
            (mul_nonneg hn (by unfold inheritedSingletonConstant; positivity)), ← mul_add]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hVpositive hn)
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hl]
      have hcost : (if l = 1 ∧ keep z [] then ENNReal.ofReal (inheritedSingletonConstant b (Cs * G)) else 0) ≤
          ENNReal.ofReal (activity z * G ^ l * inheritedSingletonConstant b Cs) := by
        split
        · rename_i he
          cases z with
          | false => rw [he.1, pow_one, show activity false = 1 from rfl, one_mul, hlocalPrice Cs G]
          | true => exact (hnotempty he.2).elim
        · exact zero_le
      have hn := mul_nonneg (hact z) (pow_nonneg hG (l))
      calc
        _ ≤ ENNReal.ofReal (activity z * G ^ l * B) +
            ENNReal.ofReal (activity z * G ^ l * inheritedSingletonConstant b Cs) := by
          apply add_le_add le_rfl
          by_cases he : l = 1 ∧ keep z []
          · rw [ite_eq_left he] at hcost ⊢
            exact hcost
          · rw [ite_eq_right he]
            exact zero_le
        _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg hn hB)
            (mul_nonneg hn (by unfold inheritedSingletonConstant; positivity)), ← mul_add]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
