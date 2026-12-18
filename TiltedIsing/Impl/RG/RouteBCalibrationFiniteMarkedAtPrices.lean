-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteReadouts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Contract
public import TiltedIsing.Impl.Reference.Geometric

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedProductionAssembly
import Mathlib.Tactic

/-! # Finite marked readouts at the Route B calibration prices -/

public section

open Classical TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- Increase the marked predecessor constants while preserving the same
cutoff rows, weights and side bounds. -/
private theorem raiseMarkedPredecessorConstants {D : KernelChart}
    {k ρ Cend Cz Cs c₁ cΓ M rate τ b ε B₀ E ET E' ET' S ST : ℝ} {m : ℕ}
    (h : Item5CommonPredecessorBounds D k ρ Cend Cz Cs c₁ cΓ M rate τ b ε B₀ m E ET S ST)
    (hE : E ≤ E') (hET : ET ≤ ET') :
    Item5CommonPredecessorBounds D k ρ Cend Cz Cs c₁ cΓ M rate τ b ε B₀ m E' ET' S ST := by
  intro P Q J F tags δ q η aIn a hδ hδε hq hη hP hQ hDiff hPT hQT birth j hj hJ
    old new s T keep t w activity ordinary U₀ components U tag
  obtain ⟨hMark, hRest⟩ :=
    h P Q J F tags hδ hδε hq hη hP hQ hDiff hPT hQT birth j hj hJ tag
  have hBorn : 0 ≤ birth.elim aIn a := by
    cases birth with
    | none => exact hDiff.1
    | some k => exact (hDiff.2.2.2 k (hj.trans hJ)).1
  have hTag : (if tag then ET * q else E) ≤ if tag then ET' * q else E' := by
    cases tag
    · simpa using hE
    · simpa using mul_le_mul_of_nonneg_right hET hq
  refine ⟨hMark.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_), hRest⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTag (by positivity))
    (mul_nonneg hBorn (by unfold memory; positivity))

/-- The proof of the weighted finite reads at the direct spatial guards
retained by the calibration chooser. -/
private theorem weightedFiniteReadouts_at_receivingPrices (D : KernelChart)
    {c₁ cΓ Cz M ρ Cend Cs κ₀ rate τ b ε B₀ CU : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs)
    (hrate : 0 < rate) (hτ : 0 ≤ τ) (hspace : rate + 12 * τ ≤ κ₀)
    (hGram : (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀)
    (hb : 1 ≤ b) (hB₀ : 1 ≤ B₀) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hUnit : Item5FiniteUnitBound D κ₀ ρ Cend Cz Cs c₁ cΓ M rate τ b (2 * b) ε CU)
    (hPred : ∀ m : ℕ, ∃ E ET : ℝ, 0 < E ∧ 0 < ET ∧ ∃ S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds D κ₀ ρ Cend Cz Cs c₁ cΓ M rate τ b ε B₀ m E ET S ST) :
    let κ := rate / 12
    ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
      (tags : Set (Option ℕ)) (tag : Bool) {δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ δ → δ ≤ ε → 0 ≤ q → 0 ≤ η → η ≤ 1 →
      P.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η j →
      Q.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η j →
      P.DifferenceBudget Q κ₀ (2 * b) ρ c₁ cΓ M η aIn a j →
      P.OrdinaryEndpointBudget κ₀ (2 * b) j tags q →
      Q.OrdinaryEndpointBudget κ₀ (2 * b) j tags q →
      let X := P.toPrimitive
      let Y := Q.toPrimitive
      let activity : ℝ := if tag then q else 1
      let select (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ (keep : ∀ o : Item5Observation, (Item5Observation.addressChronological X Y j o).Ix → Prop)
        (path : ∀ o : Item5Observation, (Item5Observation.addressChronological X Y j o).ConnectingSegments),
      (∀ o i, keep o i → select ((Item5Observation.addressChronological X Y j o).ordinaryEndpoints i)) →
      P.WeightedMarkedBoundsAt Q F κ b τ C η (m + 1) j aIn a activity keep path := by
  intro κ
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : 12 * κ = rate := by unfold κ; ring
  have hwide : 12 * κ + 12 * τ ≤ κ₀ := by rwa [hκ₁]
  have hr : (12 * κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ := by rwa [hκ₁]
  choose E ET hE hET S ST hS hST hPred using hPred
  intro m
  let Csum := ∑ o ∈ Finset.range (m + 1), (E o + ET o + S o + ST o)
  let B := 2 * Csum + 1
  have hsum₀ : 0 ≤ Csum :=
    Finset.sum_nonneg fun o _ => by positivity [hE o, hET o, hS o, hST o]
  have hB : 0 ≤ B := by unfold B; positivity
  have hsum o (ho : o ≤ m) : E o + ET o + S o + ST o ≤ Csum :=
    Finset.single_le_sum (f := fun r => E r + ET r + S r + ST r) (fun r _ => by positivity [hE r, hET r, hS r, hST r])
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ho))
  have hSideBound (tag : Bool) o (ho : o ≤ m) : (if tag then ST o else S o) ≤ B := by
    have hh := hsum o ho
    cases tag <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      unfold B <;> linarith only [hh, hsum₀, hE o, hET o, hS o, hST o]
  have hMarkBound (tag : Bool) o (ho : o ≤ m) : 2 * (if tag then ET o else E o) ≤ B := by
    have hh := hsum o ho
    cases tag <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      unfold B <;> linarith only [hh, hE o, hET o, hS o, hST o]
  obtain ⟨C₀, hC₀, scalarZero⟩ := weightedScalar_zero_le_of_admissible
    (D := D) (Cend := Cend) m hb hρ h₁.le hΓ hM hdegree
  obtain ⟨C₁, hC₁, scalarSucc⟩ := weightedScalar_positive_le_of_predecessors
    (D := D) m hb h₁.le hΓ hM hCs (zero_le_one.trans hB₀) hB hdegree
  obtain ⟨L₀, hL₀, bilinearZero⟩ := weightedBilinear_zero_le_of_admissible hb h₁.le hΓ hM hρ hCend hdegree
  obtain ⟨L₁, hL₁, bilinearSucc⟩ := weightedBilinear_positive_le_of_predecessors
    (D := D) hb h₁.le hΓ hM hCs (zero_le_one.trans hB₀) hB hdegree
  let penalty := (2 : ℝ) ^ (m + 1)
  let C := max (max (max C₀ C₁) (max L₀ L₁)) (max (B * penalty) CU)
  have hSC₀ : C₀ ≤ C := (le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..))
  have hSC₁ : C₁ ≤ C := (le_max_right ..).trans ((le_max_left ..).trans (le_max_left ..))
  have hBC₀ : L₀ ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))
  have hBC₁ : L₁ ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
  have hC : 0 < C := hC₀.trans_le hSC₀
  refine ⟨C, hC, ?_⟩
  intro P Q j F tags tag δ q η aIn a hδ hδε hq hη hη₁ hP hQ hDiff hPT hQT X Y activity select keep path hkeep
  let t := infraredScale D.shell (j + 1)
  let mass := Item5Observation.kernel (fun o =>
    ((Item5Observation.addressChronological X Y j o).markedMass D F τ (keep o) (path o) : ℂ))
  let G := (2 : ℝ) ^ (η * (j : ℝ))
  let A := activities j (1 / 4) aIn a
  have hG : 0 ≤ G := by unfold G; positivity
  have hact : 0 ≤ activity := by cases tag <;> simp [activity, hq]
  have ha u (hu : u ≤ j) : 0 ≤ a u := (hDiff.2.2.2 u hu).1
  have hA : 0 ≤ A := by
    unfold A activities
    exact add_nonneg (mul_nonneg hDiff.1 (by unfold memory; positivity))
      (Finset.sum_nonneg fun u hu => mul_nonneg (by unfold memory; positivity)
        (ha u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))))
  let cap := ENNReal.ofReal (activity * C * G ^ (m + 1) * A)
  have hUnitBound : m + 1 = 1 → ∀ k ≤ j, ∀ e v w v' w',
      let o := Item5Observation.unit k e v w v' w'
      (Item5Observation.addressChronological X Y j o).markedMass D F τ (keep o) (path o) ≤
        activity * C * memory (1 / 4) j k * A := by
    intro _ k hk e v w v' w' o
    have hu := hUnit P Q k e v w j F tags hτ hspace (by rwa [hκ₁] at hr)
      (by linarith : b ≤ 2 * b) hδ hδε hq hP hQ hDiff hPT hQT j le_rfl hk v' w' tag
      (keep o) (path o) (hkeep o)
    refine hu.trans ?_
    calc
      _ = activity * CU * memory (1 / 4) j k * A := by unfold activity A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_max_right (B * penalty) CU).trans (le_max_right ..)) hact)
        (by unfold memory; positivity)) hA
  have hReduce :
      (jointSectorMass (mass 0) κ b t 0 m ≤ cap ∧
        (∑' n, jointSectorMass (mass 1) κ b t n m) ≤ cap ∧
        jointSectorMass (mass 2) κ b t 2 m ≤ cap) →
      P.WeightedMarkedBoundsAt Q F κ b τ C η (m + 1) j aIn a activity keep path := by
    rintro ⟨hs, hr', hb'⟩
    have hcap : G ^ (m + 1) = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * η * (j : ℝ)) := by
      unfold G
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    unfold WeightedMarkedBoundsAt
    simp only [Nat.add_sub_cancel]
    exact ⟨by simpa only [cap, hcap] using hs, by simpa only [cap, hcap] using hr',
      by simpa only [cap, hcap] using hb', hUnitBound⟩
  apply hReduce
  have raiseCap {x : ℝ} (hx : x ≤ C) :
      ENNReal.ofReal (activity * x * G ^ (m + 1) * A) ≤ cap :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hact) (pow_nonneg hG _)) hA)
  have pred (o : ℕ) (birth : Option ℕ) (n : ℕ) (hn : birth.getD 0 ≤ n) (hJ : n ≤ j) (flag : Bool) :=
    hPred o P Q j F tags hδ hδε hq hη hP hQ hDiff hPT hQT birth n hn hJ flag
  obtain ⟨_, _, _, hδ₁, hz, hzδ, hU, hUlam, hcomp, hcomplam⟩ := pred 0 none j (Nat.zero_le j) le_rfl false
  have hlamδ : c₁ / cΓ * δ ≤ 1 := by
    have hU₀ := (le_max_left (1 : ℝ) _ :
      1 ≤ max 1 (max (B₀ + D.item5OrdinaryBranchLocalConstant b M)
        ((Item5InputComponent.all.card : ℝ) * (B₀ + D.item5OrdinaryBranchLocalConstant b M))))
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU₀) (div_nonneg h₁.le hΓ.le)).trans hUlam
  have hRem : (∑' n, jointSectorMass (mass 1) κ b t n m) ≤ cap := by
    let born (i : Option (Fin (j + 1))) := i.map Fin.val
    let cost (i : Option (Fin (j + 1))) := (born i).elim aIn a * memory (1 / 4) j ((born i).getD 0)
    let capAt i := ENNReal.ofReal (activity * C * G ^ (m + 1) * cost i)
    let c := if tag then ET m else E m
    have hc : 0 ≤ c := by cases tag <;> simp [c, (hE m).le, (hET m).le]
    have hcB : c ≤ B := by
      have h := hMarkBound tag m le_rfl
      change 2 * c ≤ B at h
      linarith only [h, hc]
    have hStart : ((2 : ℝ) ^ (η * (j + 1 : ℕ))) ^ (m + 1) ≤ penalty * G ^ (m + 1) := by
      unfold penalty G
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have he : η * (j + 1 : ℕ) * (m + 1 : ℕ) = η * (j : ℝ) * (m + 1 : ℕ) + (m + 1 : ℕ) * η := by
        push_cast
        ring
      rw [he]
      have hh := mul_le_mul_of_nonneg_left hη₁ (Nat.cast_nonneg (α := ℝ) (m + 1))
      linarith only [hh]
    have hj' (i : Option (Fin (j + 1))) : (born i).getD 0 ≤ j := by
      cases i with
      | none => exact Nat.zero_le _
      | some k => exact Nat.le_of_lt_succ k.isLt
    have ha' (i : Option (Fin (j + 1))) : 0 ≤ (born i).elim aIn a := by
      cases i with
      | none => exact hDiff.1
      | some k => exact ha k.val (Nat.le_of_lt_succ k.isLt)
    refine (Item5Observation.sum_weightedRemainderSector_le_of_switchEnvelopes X Y hP.2.2.1 hQ.2.2.1
      j m F hκ.le (zero_le_one.trans hb) hτ select keep path hkeep capAt ?_).trans ?_
    · intro i
      have hmem : memory (3 / 4) j ((born i).getD 0) ≤ memory (1 / 4) j ((born i).getD 0) := by
        unfold memory
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      have hg₁ : 0 ≤ ((2 : ℝ) ^ (η * (j + 1 : ℕ))) ^ (m + 1) := by positivity
      have ht : (if tag then ET m * q else E m) = activity * c := by
        cases tag <;> simp [c, activity, mul_comm]
      have hcG : c * ((2 : ℝ) ^ (η * (j + 1 : ℕ))) ^ (m + 1) ≤ C * G ^ (m + 1) := calc
        _ ≤ B * (penalty * G ^ (m + 1)) := mul_le_mul hcB hStart hg₁ hB
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_left (B * penalty) CU).trans (le_max_right ..)) (pow_nonneg hG _)
      have hr : (activity * c) * ((2 : ℝ) ^ (η * (j + 1 : ℕ))) ^ (m + 1) *
          ((born i).elim aIn a * memory (3 / 4) j ((born i).getD 0)) ≤
          activity * C * G ^ (m + 1) * cost i := by
        rw [mul_assoc activity, mul_assoc activity C]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hcG hact)
          (mul_le_mul_of_nonneg_left hmem (ha' i))
          (mul_nonneg (ha' i) (by unfold memory; positivity)) (by positivity)
      have hprice : (if tag then ET m * q else E m) * ((2 : ℝ) ^ (η * (j + 1 : ℕ))) ^ (m + 1) *
          ((born i).elim aIn a * memory (3 / 4) j ((born i).getD 0)) ≤
          activity * C * G ^ (m + 1) * cost i := by
        rw [ht]
        exact hr
      have h := (pred m (born i) j (hj' i) le_rfl tag).1
      rw [hκ₁]
      cases i <;> exact h.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal hprice)
    · have hn i : 0 ≤ activity * C * G ^ (m + 1) * cost i := by
        have hcost : 0 ≤ cost i := mul_nonneg (ha' i) (by unfold memory; positivity)
        positivity
      have hcost : (∑ i, cost i) = A := by
        rw [Fintype.sum_option]
        change aIn * memory (1 / 4) j 0 + ∑ i : Fin (j + 1), a i.val * memory (1 / 4) j i.val = _
        simp only [A, activities, mul_comm (a _) (memory _ _ _)]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => memory (1 / 4) j k * a k)]
      rw [show ∑ i, capAt i = ENNReal.ofReal (∑ i, activity * C * G ^ (m + 1) * cost i) from
        (ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)).symm, ← Finset.mul_sum, hcost]
  cases j with
  | zero =>
    have hsz := scalarZero P Q 0 F tags tag hκ.le hτ hwide hr (by linarith : b ≤ 2 * b)
      hδ hδ₁ hlamδ hq hP hQ hDiff hPT hQT keep path hkeep
    have hbz := bilinearZero P Q 0 F tags hκ.le hτ hwide hr (by linarith : b ≤ 2 * b)
      hδ hδ₁ hq hlamδ hz hcomp hcomplam hP hQ hDiff hPT hQT tag keep path hkeep
    refine ⟨?_, hRem, ?_⟩
    · exact hsz.trans (by simpa only [G, Nat.cast_zero, mul_zero, Real.rpow_zero, one_pow, mul_one] using
        (raiseCap hSC₀))
    · by_cases hm : m = 0
      swap
      · rw [Item5Observation.jointSectorMass_bilinear_eq_zero_of_pos _ _ _ _ _ _ (Nat.pos_of_ne_zero hm)]
        exact zero_le
      rw [hm]
      have hAz : A = aIn + a 0 := by simp [A, activities, memory]
      refine hbz.trans ?_
      simpa only [G, Nat.cast_zero, mul_zero, Real.rpow_zero, one_pow, mul_one, hAz, activity,
        mul_comm (if tag then q else 1 : ℝ) L₀]
        using (raiseCap hBC₀)
  | succ n =>
    let k := n + 1
    let s := infraredScale D.shell k
    let old (birth : Option ℕ) := birth.elim X (X.replaceBefore Y)
    let new (birth : Option ℕ) := X.replaceBefore Y (birth.elim 0 Nat.succ)
    let act (flag : Bool) : ℝ := if flag then q else 1
    let selectFlag (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ z ∈ ts, z ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (selectFlag flag)
    let cost (birth : Option ℕ) := birth.elim aIn a * memory (1 / 4) k (birth.getD 0)
    have hOrd (birth : Option ℕ) (hh : birth.getD 0 ≤ k) (Z : Item5PrimitivePrefix D)
        (hZ : Z = old birth ∨ Z = new birth) (flag : Bool) :
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z k F τ (selectFlag flag)) (12 * κ) b s s ≤
          ENNReal.ofReal (B₀ * (if flag then q else δ)) := by
      rw [hκ₁]
      exact ((pred 0 birth k hh le_rfl flag).2.2.1 Z hZ).1
    have hSide (birth : Option ℕ) (hh : birth.getD 0 ≤ k) (Z : Item5PrimitivePrefix D)
        (hZ : Z = old birth ∨ Z = new birth) (flag : Bool) (o : ℕ) (ho : o ≤ m) :
        Env (item5RelativeOccurrenceRow (Z.addressRemainder k)
          (D.item5PositiveAddressTransport.remainder Z k o) F (w flag) (12 * κ) b s s)
          (ENNReal.ofReal (act flag * G ^ (o + 1) * B)) := by
      rw [hκ₁]
      have hf : 0 ≤ act flag := by cases flag <;> simp [act, hq]
      exact ((pred o birth k hh le_rfl flag).2.2.1 Z hZ).2.of_le (fun _ _ => le_rfl)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hSideBound flag o ho)
          (mul_nonneg hf (pow_nonneg hG _))))
    have hOrdMark (birth : Option ℕ) (hh : birth.getD 0 < k) (flag : Bool) :
        Item5OrdinaryRow.mass (fun p => ((old birth).addressRemainderChange (new birth) k p.slot).cutoffMass F (w flag))
          (12 * κ) b s s ≤ ENNReal.ofReal (cost birth * act flag * B₀) := by
      rw [hκ₁]
      exact (pred 0 birth n (Nat.le_of_lt_succ hh) (Nat.le_succ n) flag).2.1.trans_eq
        (congrArg ENNReal.ofReal (by unfold cost; ring))
    have hMark (birth : Option ℕ) (hh : birth.getD 0 < k) (o : ℕ) (ho : o ≤ m) (flag : Bool) :
        Env (item5RelativeOccurrenceRow ((old birth).addressRemainderChange (new birth) k)
          (D.item5PositiveAddressTransport.marked (old birth) (new birth) k o) F (w flag) (12 * κ) b s s)
          (ENNReal.ofReal (cost birth * act flag * G ^ (o + 1) * B)) := by
      rw [hκ₁]
      refine (pred o birth n (Nat.le_of_lt_succ hh) (Nat.le_succ n) flag).1.of_le (fun _ _ => le_rfl)
        (ENNReal.ofReal_le_ofReal ?_)
      let c := if flag then ET o else E o
      let x := birth.elim aIn a
      let f := act flag * G ^ (o + 1) * x
      have hx : 0 ≤ x := by
        cases birth with
        | none => exact hDiff.1
        | some i => exact ha i hh.le
      have hf : 0 ≤ f := by
        have hflag : 0 ≤ act flag := by cases flag <;> simp [act, hq]
        unfold f
        positivity
      have hc : 0 ≤ c := by cases flag <;> simp [c, (hE o).le, (hET o).le]
      have hmem : 0 ≤ memory (1 / 4) k (birth.getD 0) := by unfold memory; positivity
      calc
        _ = c * f * memory (3 / 4) n (birth.getD 0) := by
          have ht : (if flag then ET o * q else E o) = c * act flag := by cases flag <;> simp [c, act]
          rw [ht]
          unfold f G
          ring
        _ ≤ c * f * (2 * memory (1 / 4) k (birth.getD 0)) :=
          mul_le_mul_of_nonneg_left (predecessorMemory_le (Nat.le_of_lt_succ hh)) (mul_nonneg hc hf)
        _ = (2 * c) * (f * memory (1 / 4) k (birth.getD 0)) := by ring
        _ ≤ B * (f * memory (1 / 4) k (birth.getD 0)) :=
          mul_le_mul_of_nonneg_right (hMarkBound flag o ho) (mul_nonneg hf hmem)
        _ = _ := by unfold f cost x; ring
    refine ⟨?_, hRem, ?_⟩
    · have hsp := scalarSucc P Q n k le_rfl F tags tag hκ.le hτ hr hδ hq hz hzδ
        hP hQ hDiff hPT hQT hU hUlam hOrd hSide hOrdMark hMark keep path hkeep
      exact hsp.trans (raiseCap hSC₁)
    · by_cases hm : m = 0
      swap
      · rw [Item5Observation.jointSectorMass_bilinear_eq_zero_of_pos _ _ _ _ _ _ (Nat.pos_of_ne_zero hm)]
        exact zero_le
      rw [hm]
      have hbp := bilinearSucc P Q n k le_rfl F tags tag hκ.le hτ hr hδ hq hz hzδ
        hP hQ hDiff hPT hQT hU hUlam hOrd
        (fun birth hh Z hZ flag => by simpa only [zero_add, pow_one] using hSide birth hh Z hZ flag 0 (Nat.zero_le m))
        hOrdMark (fun birth hh flag => by simpa only [zero_add, pow_one] using hMark birth hh 0 (Nat.zero_le m) flag)
        keep path hkeep
      refine hbp.trans ?_
      simpa only [hm, zero_add, pow_one, activity, mul_comm (if tag then q else 1 : ℝ) L₁] using
        (raiseCap hBC₁)

/-- At the receiving prices, the common predecessors bound the original
finite marked expansion. The estimate keeps the chooser's degree and is
uniform over both admitted runs, the activity and the shell. -/
theorem finiteMarkedBounds_of_calibrationPredecessors
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    {c₁ cΓ κ₀ rate τ b ε B₀ CU : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hrate : 0 < rate)
    (hτ : 0 ≤ τ) (hspace : rate + 12 * τ ≤ κ₀)
    (hGram : (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀)
    (hb : 1 ≤ b) (hB₀ : 1 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hUnit : Item5FiniteUnitBound D κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) ε CU)
    (hPred : ∀ m : ℕ, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds D κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b ε B₀ m E ET S ST) :
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
      ∀ (X Y : Item5PrescribedExpansion D) (δ Q : ℝ) (j : ℕ),
        0 ≤ δ → δ ≤ ε →
        X.Admissible κ₀ (2 * b) 1 1 1 1 c₁ cΓ 1 δ 0 j →
        Y.Admissible κ₀ (2 * b) 1 1 1 1 c₁ cΓ 1 δ 0 j →
        X.DifferenceBudget Y κ₀ (2 * b) 1 c₁ cΓ 1 0 Q
          (fun t => Q * decay (1 / 32) ^ t) j →
        X.FiniteMarkedBounds Y hValid (rate / 12) b C 0 m j Q
          (fun t => Q * decay (1 / 32) ^ t) := by
  have hPred' m : ∃ E ET : ℝ, 0 < E ∧ 0 < ET ∧ ∃ S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds D κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b ε B₀ m E ET S ST := by
    obtain ⟨E, ET, S, ST, hS, hST, h⟩ := hPred m
    exact ⟨max 1 E, max 1 ET, one_pos.trans_le (le_max_left ..),
      one_pos.trans_le (le_max_left ..), S, ST, hS, hST,
      raiseMarkedPredecessorConstants h (le_max_right ..) (le_max_right ..)⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨C, hC, read⟩ := weightedFiniteReadouts_at_receivingPrices D h₁ hΓ
    zero_le_one one_pos zero_le_one zero_le_one hrate hτ hspace hGram hb hB₀ hdegree hUnit hPred' n
  refine ⟨C, hC, ?_⟩
  intro X Y δ Q j hδ hδε hX hY hXY
  let a : ℕ → ℝ := fun t => Q * decay (1 / 32) ^ t
  apply X.finiteMarkedBounds_of_weighted Y hValid (rate / 12) κ₀ b (2 * b) τ C 0 (n + 1) j Q a
  intro F path
  have noTags (Z : Item5PrescribedExpansion D) :
      Z.OrdinaryEndpointBudget κ₀ (2 * b) j ∅ 1 := by simp [OrdinaryEndpointBudget]
  refine ⟨?_, ?_⟩
  · exact read X Y j F ∅ false hδ hδε zero_le_one le_rfl zero_le_one hX hY hXY
      (noTags X) (noTags Y) (fun _ _ => True) path (fun _ _ _ h => (Bool.false_ne_true h).elim)
  · intro tags q hq hXT hYT
    exact read X Y j F tags true hδ hδε hq le_rfl zero_le_one hX hY hXY hXT hYT
      (fun o i => ∃ l ∈ (Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o).ordinaryEndpoints i,
        l ∈ tags) path (fun _ _ hi _ => hi)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
end
