-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthComponentActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedSeriesBudget

import Mathlib.Tactic

/-! # Sum positive-shell child-birth activities over the original allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent (birthLocalSize)

/-- Price the actual component array for both tag choices. Untouched empty
children pay the ordinary activity except at the designated tag provider. -/
theorem birthChildSeries_le_of_history
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1) (F : Item5Cutoff)
    (tags : Set (Option ℕ)) {κ τ b M Cs a δ q G B₀ B lam : ℝ}
    (hb : 1 ≤ b) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hG : 0 ≤ G) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (hlam : 0 ≤ lam) :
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
    let L := max 1 (max U (max V (B + inheritedSingletonConstant b Cs)))
    let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    U * δ ≤ 1 → lam * (U * δ) ≤ 1 → birthLocalSize H K ≤ a →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ‖1 + (Z.history t).2‖ ≤ 2) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
      keep tag [some t] → max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ ordinary tag) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
        ENNReal.ofReal (B₀ * ordinary tag)) →
    ∀ tag,
      let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
        (item5AllocationSlots owner i).length
      let A r owner k z i := ∑ c ∈ Item5InputComponent.all,
        birthChildComponentCap X Y j F κ τ b (M * s) (Cs * G) (a * G) M (keep z) k i c
          (l r owner i) (ENNReal.ofReal (activity z * G ^ l r owner i * B))
      inheritedBranchSeries word hw lam tag A ≤
        ENNReal.ofReal (activity tag * a * G ^ (m + 1)) *
          (ENNReal.ofReal U *
            (ENNReal.ofReal (4 * lam * V) + (ENNReal.ofReal L) ^ (m + 3) * S)) := by
  intro t s H K keep ordinary activity U C V L S hUδ hsmall hchange hnorm hlocal hOrd tag l A
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hx : 0 ≤ U * δ := mul_nonneg hU₀ hδ
  have hδ₁ : δ ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hδ : δ ≤ U * δ).trans hUδ
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hV : 0 ≤ V := (add_nonneg hC₀ (by positivity)).trans (le_max_left _ _)
  have hVempty : C + 18 * B₀ ≤ V := le_max_left _ _
  have hVpositive : 18 * B + inheritedSingletonConstant b 1 ≤ V := le_max_right _ _
  have hL : 1 ≤ L := le_max_left _ _
  have hVL : V ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBL : B + inheritedSingletonConstant b Cs ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hact (z : Bool) : 0 ≤ activity z := by cases z <;> simp [activity, hq]
  have hord (z : Bool) : 0 ≤ ordinary z := by cases z <;> simp [ordinary, hq, hδ]
  have hnotempty : ¬ keep true [] := by simp [keep]
  have localBound (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (z : Bool) :
      A r owner k z i ≤
        if i = k then ENNReal.ofReal (a * activity z * G ^ l r owner i * V)
        else if l r owner i = 0 then ENNReal.ofReal (U * ordinary z)
        else ENNReal.ofReal (activity z * G ^ l r owner i * (B + inheritedSingletonConstant b Cs)) := by
    let Z := if i < k then Y else X
    have hZ : Z = X ∨ Z = Y := by unfold Z; split <;> simp
    have hZ₁ : max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ 1 :=
      (hlocal Z hZ false (by simp [keep])).trans hδ₁
    have harray := birthChildComponentCap_sum_le_of_history X Y j F κ τ b M (Cs * G) (a * G)
      a (ordinary z) hb hM (keep z) k i (l r owner i) (ENNReal.ofReal (B₀ * ordinary z))
      (ENNReal.ofReal (activity z * G ^ l r owner i * B)) ENNReal.ofReal_lt_top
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
    by_cases hl : l r owner i = 0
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
        have hp : ENNReal.ofReal (18 * a) * ENNReal.ofReal (activity z * G ^ l r owner i * B) =
            ENNReal.ofReal (a * activity z * G ^ l r owner i * (18 * B)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        have hcost : (if l r owner i = 1 ∧ keep z [] then ENNReal.ofReal (inheritedSingletonConstant b (a * G)) else 0) ≤
            ENNReal.ofReal (a * activity z * G ^ l r owner i * inheritedSingletonConstant b 1) := by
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
        have hn := mul_nonneg (mul_nonneg ha (hact z)) (pow_nonneg hG (l r owner i))
        calc
          _ ≤ ENNReal.ofReal (a * activity z * G ^ l r owner i * (18 * B)) +
              ENNReal.ofReal (a * activity z * G ^ l r owner i * inheritedSingletonConstant b 1) := by
            apply add_le_add hp.le
            by_cases he : l r owner i = 1 ∧ keep z []
            · rw [ite_eq_left he] at hcost ⊢
              exact hcost
            · rw [ite_eq_right he]
              exact zero_le
          _ ≤ _ := by
            rw [← ENNReal.ofReal_add (mul_nonneg hn (by positivity))
              (mul_nonneg hn (by unfold inheritedSingletonConstant; positivity)), ← mul_add]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hVpositive hn)
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hl]
        have hcost : (if l r owner i = 1 ∧ keep z [] then ENNReal.ofReal (inheritedSingletonConstant b (Cs * G)) else 0) ≤
            ENNReal.ofReal (activity z * G ^ l r owner i * inheritedSingletonConstant b Cs) := by
          split
          · rename_i he
            cases z with
            | false => rw [he.1, pow_one, show activity false = 1 from rfl, one_mul, hlocalPrice Cs G]
            | true => exact (hnotempty he.2).elim
          · exact zero_le
        have hn := mul_nonneg (hact z) (pow_nonneg hG (l r owner i))
        calc
          _ ≤ ENNReal.ofReal (activity z * G ^ l r owner i * B) +
              ENNReal.ofReal (activity z * G ^ l r owner i * inheritedSingletonConstant b Cs) := by
            apply add_le_add le_rfl
            by_cases he : l r owner i = 1 ∧ keep z []
            · rw [ite_eq_left he] at hcost ⊢
              exact hcost
            · rw [ite_eq_right he]
              exact zero_le
          _ = _ := by
            rw [← ENNReal.ofReal_add (mul_nonneg hn hB)
              (mul_nonneg hn (by unfold inheritedSingletonConstant; positivity)), ← mul_add]
  let x := U * δ
  let Q := ENNReal.ofReal (U * q)
  let g := ENNReal.ofReal G
  let d := ENNReal.ofReal a
  let K' := ENNReal.ofReal L
  have hactivity (z : Bool) : ENNReal.ofReal (activity z) ≤ if z then Q else 1 := by
    cases z with
    | false => simp [activity]
    | true => exact ENNReal.ofReal_le_ofReal (by
        simpa only [activity, ite_true, one_mul] using mul_le_mul_of_nonneg_right hU hq)
  have hcast (d' : ℝ) (hd' : 0 ≤ d') (z : Bool) (n : ℕ) (w : ℝ) :
      ENNReal.ofReal (d' * activity z * G ^ n * w) ≤
        ENNReal.ofReal d' * (if z then Q else 1) * g ^ n * ENNReal.ofReal w := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hd' (hact z)) (pow_nonneg hG _)),
      ENNReal.ofReal_mul (mul_nonneg hd' (hact z)), ENNReal.ofReal_mul hd', ENNReal.ofReal_pow hG]
    gcongr
    exact hactivity z
  have hfull r owner k i (h : l r owner k = m + 1) :
      A r owner k false i ≤ (if i = k then d * g ^ (m + 1) * ENNReal.ofReal V else ENNReal.ofReal x) ∧
      A r owner k true i ≤ Q * (if i = k then d * g ^ (m + 1) * ENNReal.ofReal V else 1) := by
    by_cases hi : i = k
    · subst i
      constructor
      · exact (localBound r owner k k false).trans (by
          simpa only [ite_true, h, Bool.false_eq_true, ite_false, mul_one] using hcast a ha false (m + 1) V)
      · exact (localBound r owner k k true).trans (by
          simpa only [ite_true, h, mul_assoc, mul_left_comm] using hcast a ha true (m + 1) V)
    · have hl : l r owner i = 0 := allocationLength_eq_zero_of_full owner h hi
      exact ⟨by simpa only [hi, ite_false, hl, ite_true, ordinary, Bool.false_eq_true, x] using localBound r owner k i false,
        by simpa only [hi, ite_false, hl, ite_true, mul_one, ordinary, Q] using localBound r owner k i true⟩
  have hlower r owner k p i (_ : l r owner k < m + 1) :
      A r owner k (if tag then i == p else false) i ≤
        (if i = k then d else 1) * (if tag = true ∧ i = p then Q else 1) * g ^ l r owner i *
          (if i ≠ k ∧ i ≠ p ∧ l r owner i = 0 then ENNReal.ofReal x else K') := by
    let z := if tag then i == p else false
    have hz : (if z then Q else 1) = (if tag = true ∧ i = p then Q else 1) := by
      cases tag <;> simp [z, beq_iff_eq]
    rw [← hz]
    apply (localBound r owner k i z).trans
    by_cases hi : i = k
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp only [hi, ne_eq, not_true_eq_false, false_and, ite_false]
      exact (hcast a ha z _ V).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hVL) _)
    · rw [ite_eq_right hi, ite_eq_right hi, one_mul]
      by_cases hl : l r owner i = 0
      · rw [ite_eq_left hl, hl, pow_zero, mul_one]
        by_cases hp : i = p
        · subst p
          simp only [ne_eq, not_true_eq_false, and_false, false_and, ite_false]
          cases tag with
          | false =>
            simpa [z, ordinary, x] using (ENNReal.ofReal_le_ofReal (hUδ.trans hL))
          | true =>
            simpa [z, ordinary, Q] using (le_mul_of_one_le_right (zero_le : 0 ≤ Q)
              (show 1 ≤ K' by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hL))
        · simp [hi, hp, z, ordinary, x]
      · rw [ite_eq_right hl]
        simp only [hl, and_false, ite_false]
        have hbound := (hcast 1 zero_le_one z (l r owner i) (B + inheritedSingletonConstant b Cs)).trans
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal hBL) _)
        simpa only [one_mul, ENNReal.ofReal_one] using hbound
  have h := inheritedBranchSeries_le_of_activityArrays word hw lam x V V tag hlam hx hUδ hV hV hsmall
    K' g Q d (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hL) A hfull hlower
  dsimp only at h
  rw [hw] at h
  have hf : (if tag then Q else 1) * (d * g ^ (m + 1)) =
      ENNReal.ofReal (activity tag * a * G ^ (m + 1)) * (if tag then ENNReal.ofReal U else 1) := by
    cases tag <;> simp only [activity, Q, d, g, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one,
      ENNReal.ofReal_mul hU₀, ENNReal.ofReal_mul hq, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (mul_nonneg hq ha),
      ENNReal.ofReal_pow hG]
    ac_rfl
  -- The tagged sibling pays U only when it supplies the tag. A common
  -- factor U provides a cap uniform in the two choices of tag.
  refine h.trans ?_
  rw [hf]
  have hU' : 1 ≤ ENNReal.ofReal U := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hU
  have hxV : x * V ≤ V := mul_le_of_le_one_left hV hUδ
  have hprice : (if tag then ENNReal.ofReal (2 * lam * (x * V + V)) else ENNReal.ofReal (2 * lam * x * V)) ≤
      ENNReal.ofReal (4 * lam * V) := by
    have hp : 2 * lam * (x * V + V) ≤ 4 * lam * V := by
      calc
        _ ≤ 2 * lam * (V + V) := mul_le_mul_of_nonneg_left (add_le_add_left hxV V) (by positivity)
        _ = _ := by ring
    apply le_trans (b := ENNReal.ofReal (2 * lam * (x * V + V))) _ (ENNReal.ofReal_le_ofReal hp)
    cases tag
    · apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc (2 * lam) x V]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) (by positivity)
    · exact le_rfl
  rw [mul_assoc]
  apply mul_le_mul_right
  exact mul_le_mul' (by cases tag <;> simp [hU']) (add_le_add hprice le_rfl)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
