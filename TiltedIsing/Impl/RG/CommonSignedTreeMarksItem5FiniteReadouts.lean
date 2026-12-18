-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteReadoutReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedReadouts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearInitialShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearPositiveShell
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedRemainderProjection

import Mathlib.Tactic

/-! # One reserve for all four weighted finite readouts -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- All four weighted finite reads use the same spatial and degree
reserve, the same chronological cutoff, and the same tag predicate.
The thresholds and weights precede the source order. -/
theorem weightedFiniteReadouts_le_of_admissible (D : KernelChart)
    {c₁ cΓ Cz M ρ Cend Cs κ₀ ℓ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs) (hκ₀ : 0 < κ₀)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ κ τ b ε : ℝ, 0 < κ ∧ 0 < τ ∧ 12 * κ + 12 * τ ≤ κ₀ ∧ 8 ≤ b ∧ 0 < ε ∧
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
  obtain ⟨rate, τ, b, ε, B₀, hrate, hτ, hspace, hb₈, hε, hB₀, hdegree, CU, hCU, hUnit, hPred⟩ :=
    sourceRemainder_commonPredecessors_with_unit_of_admissible D h₁ hΓ hCz hM hρ hCend hCs hκ₀ hℓ₀ hℓ hValid
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 8).trans hb₈
  let κ := rate / 12
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : 12 * κ = rate := by unfold κ; ring
  have hwide : 12 * κ + 12 * τ ≤ κ₀ := by rw [hκ₁]; linarith
  have hr : (12 * κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ := by
    rw [hκ₁]
    have htwo : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    exact (mul_le_mul_of_nonneg_left htwo (add_nonneg hrate.le hτ.le)).trans (by linarith)
  choose E ET hE hET S ST hS hST hPred using hPred
  refine ⟨κ, τ, b, ε, hκ, hτ, hwide, hb₈, hε, ?_⟩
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
  have hspaceUnit : rate + 12 * τ ≤ κ₀ := by linarith only [hspace, hrate]
  have hUnitBound : m + 1 = 1 → ∀ k ≤ j, ∀ e v w v' w',
      let o := Item5Observation.unit k e v w v' w'
      (Item5Observation.addressChronological X Y j o).markedMass D F τ (keep o) (path o) ≤
        activity * C * memory (1 / 4) j k * A := by
    intro _ k hk e v w v' w' o
    have hu := hUnit P Q k e v w j F tags hτ.le hspaceUnit (by rwa [hκ₁] at hr)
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
      j m F hκ.le (zero_le_one.trans hb) hτ.le select keep path hkeep capAt ?_).trans ?_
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
    have hsz := scalarZero P Q 0 F tags tag hκ.le hτ.le hwide hr (by linarith : b ≤ 2 * b)
      hδ hδ₁ hlamδ hq hP hQ hDiff hPT hQT keep path hkeep
    have hbz := bilinearZero P Q 0 F tags hκ.le hτ.le hwide hr (by linarith : b ≤ 2 * b)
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
    · have hsp := scalarSucc P Q n k le_rfl F tags tag hκ.le hτ.le hr hδ hq hz hzδ
        hP hQ hDiff hPT hQT hU hUlam hOrd hSide hOrdMark hMark keep path hkeep
      exact hsp.trans (raiseCap hSC₁)
    · by_cases hm : m = 0
      swap
      · rw [Item5Observation.jointSectorMass_bilinear_eq_zero_of_pos _ _ _ _ _ _ (Nat.pos_of_ne_zero hm)]
        exact zero_le
      rw [hm]
      have hbp := bilinearSucc P Q n k le_rfl F tags tag hκ.le hτ.le hr hδ hq hz hzδ
        hP hQ hDiff hPT hQT hU hUlam hOrd
        (fun birth hh Z hZ flag => by simpa only [zero_add, pow_one] using hSide birth hh Z hZ flag 0 (Nat.zero_le m))
        hOrdMark (fun birth hh flag => by simpa only [zero_add, pow_one] using hMark birth hh 0 (Nat.zero_le m) flag)
        keep path hkeep
      refine hbp.trans ?_
      simpa only [hm, zero_add, pow_one, activity, mul_comm (if tag then q else 1 : ℝ) L₁] using
        (raiseCap hBC₁)

/-- The original weighted finite bounds hold for both the unrestricted
occurrences and the occurrences requiring a surviving ordinary tag. -/
theorem weightedMarkedBounds_of_admissible (D : KernelChart)
    {c₁ cΓ Cz M ρ Cend Cs κ₀ ℓ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs) (hκ₀ : 0 < κ₀)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ κ τ b ε : ℝ, 0 < κ ∧ 0 < τ ∧ 12 * κ + 12 * τ ≤ κ₀ ∧ 8 ≤ b ∧ 0 < ε ∧
    ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j : ℕ) {δ η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ δ → δ ≤ ε → 0 ≤ η → η ≤ 1 →
      P.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η j →
      Q.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η j →
      P.DifferenceBudget Q κ₀ (2 * b) ρ c₁ cΓ M η aIn a j →
      P.WeightedMarkedBounds Q κ κ₀ b (2 * b) τ C η m j aIn a := by
  obtain ⟨κ, τ, b, ε, hκ, hτ, hwide, hb, hε, read⟩ :=
    weightedFiniteReadouts_le_of_admissible D h₁ hΓ hCz hM hρ hCend hCs hκ₀ hℓ₀ hℓ hValid
  refine ⟨κ, τ, b, ε, hκ, hτ, hwide, hb, hε, ?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨C, hC, read⟩ := read n
  refine ⟨C, hC, ?_⟩
  intro P Q j δ η aIn a hδ hδε hη hη₁ hP hQ hDiff F path
  have noTags (Z : Item5PrescribedExpansion D) : Z.OrdinaryEndpointBudget κ₀ (2 * b) j ∅ 1 := by
    simp [OrdinaryEndpointBudget]
  refine ⟨?_, ?_⟩
  · exact read P Q j F ∅ false hδ hδε zero_le_one hη hη₁ hP hQ hDiff
      (noTags P) (noTags Q) (fun _ _ => True) path (fun _ _ _ h => (Bool.false_ne_true h).elim)
  · intro tags q hq hPT hQT
    exact read P Q j F tags true hδ hδε hq hη hη₁ hP hQ hDiff hPT hQT
      (fun o i => ∃ t ∈ (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive j o).ordinaryEndpoints i,
        t ∈ tags) path (fun _ _ hi _ => hi)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
