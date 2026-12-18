-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovariancePositiveCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities

import Mathlib.Tactic

/-! # Numerical activity caps for positive-shell covariance births -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The ordinary smallness factor pays the finite number of components
once per empty allocation. A positive allocation absorbs this factor in
the order-dependent growth bound. The required activity remains a
multiplicative factor, including when it vanishes. -/
theorem covarianceActivityCaps_of_bounds {D : KernelChart}
    (Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b M Cs g δ q B₀ K : ℝ} (B : Bool → ℕ → ℝ)
    (hCs : 0 ≤ Cs) (hg : 0 ≤ g) (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hB₀ : 0 ≤ B₀)
    (hB : ∀ a u, u ≤ m → 0 ≤ B a u) (hK : 1 ≤ K)
    (hKB : ∀ a u, u ≤ m → (Item5InputComponent.all.card : ℝ) *
        (B a u + if a then 0 else inheritedSingletonConstant b Cs) ≤ K)
    (hζ : ‖1 + (Y.history (j + 1)).2‖ ≤ 2) :
    let k : ℝ := Item5InputComponent.all.card
    let D₀ := D.item5OrdinaryBranchLocalConstant b M
    let U := max 1 (k * (B₀ + D₀))
    let keep (a : Bool) (ts : List (Option ℕ)) := a = true → ∃ v ∈ ts, v ∈ tags
    let localActivity (a : Bool) := if a then q else δ
    let ord a := ENNReal.ofReal (B₀ * localActivity a)
    let ρ (a : Bool) := if a then q else 1
    let pred a u := ENNReal.ofReal (ρ a * g ^ (u + 1) * B a u)
    let cap a (l : ℕ) := if l = 0 then ord a +
      (if keep a [some (j + 1)] then ENNReal.ofReal (D₀ * localActivity a) else 0)
      else pred a (l - 1) + ‖1 + (Y.history (j + 1)).2‖ₑ *
        (if l = 1 ∧ keep a [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * (Cs * g))) else 0)
    U * δ ≤ 1 →
    ∀ (tag provider : Bool) (l : ℕ), l ≤ m + 1 →
      (Item5InputComponent.all.card : ENNReal) * cap (tag && provider) l ≤
        (if provider then ENNReal.ofReal (if tag then U * q else 1)
          else if l = 0 then ENNReal.ofReal (U * δ) else 1) *
          (ENNReal.ofReal (K * g)) ^ l := by
  intro k D₀ U keep localActivity ord ρ pred cap hsmall tag provider l hl
  have hk : 0 ≤ k := by unfold k; positivity
  have hU : 1 ≤ U := le_max_left _ _
  have hD₀ : 0 ≤ D₀ := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hact a : 0 ≤ localActivity a := by cases a <;> assumption
  have hρ a : 0 ≤ ρ a := by cases a <;> simp [ρ, hq]
  have hcast : ENNReal.ofReal k = (Item5InputComponent.all.card : ENNReal) :=
    ENNReal.ofReal_natCast _
  have hS : 0 ≤ inheritedSingletonConstant b Cs := by unfold inheritedSingletonConstant; positivity
  have hEmpty a :
      ENNReal.ofReal k * cap a 0 ≤ ENNReal.ofReal (U * localActivity a) := by
    have hc : cap a 0 ≤ ENNReal.ofReal (B₀ * localActivity a) +
        ENNReal.ofReal (D₀ * localActivity a) := by
      unfold cap ord
      rw [ite_eq_left rfl]
      apply add_le_add le_rfl
      split <;> simp
    refine (mul_le_mul_right hc _).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hB₀ (hact a)) (mul_nonneg hD₀ (hact a)),
      ← ENNReal.ofReal_mul hk, ← add_mul, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (hact a))
  have hPos a u (hu : u ≤ m) :
      ENNReal.ofReal k * cap a (u + 1) ≤ ENNReal.ofReal (ρ a) *
        (ENNReal.ofReal (K * g)) ^ (u + 1) := by
    have hlocal := inheritedAllocatedChildBudget_le_of_positive Y Y j F κ τ b (M * infraredScale D.shell (j + 1))
      Cs g tags (1 : Fin 2) (0 : Fin 2) a (pred a u) (Nat.succ_pos u) hCs hζ
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have htag (p : Prop) : ((0 : Fin 2) ≠ 1 ∧ p) ↔ p := and_iff_right hne
    have hc : cap a (u + 1) ≤ pred a u + if a = false ∧ u = 0 then
        ENNReal.ofReal (inheritedSingletonConstant b Cs) * ENNReal.ofReal g else 0 := by
      simpa only [cap, keep, inheritedAllocatedChildBudget, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel, Nat.succ.injEq, htag, mul_ite, mul_zero] using hlocal
    have hs : cap a (u + 1) ≤ ENNReal.ofReal (ρ a * g ^ (u + 1) *
        (B a u + if a then 0 else inheritedSingletonConstant b Cs)) := by
      refine hc.trans ?_
      cases a with
      | true => simp [pred, ρ]
      | false =>
        cases u with
        | zero =>
          simp only [pred, ρ, Bool.false_eq_true, ite_false, and_self, ite_true, Nat.zero_add, pow_one, one_mul]
          rw [← ENNReal.ofReal_mul hS, ← ENNReal.ofReal_add (mul_nonneg hg (hB false 0 hu)) (mul_nonneg hS hg)]
          exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
        | succ u =>
          simp only [pred, ρ, Bool.false_eq_true, ite_false, Nat.succ_ne_zero, and_false,
            add_zero, one_mul]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS) (pow_nonneg hg _))
    refine (mul_le_mul_right hs _).trans ?_
    have hKg : 0 ≤ K * g := mul_nonneg (zero_le_one.trans hK) hg
    rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_pow hKg, ← ENNReal.ofReal_mul (hρ a)]
    apply ENNReal.ofReal_le_ofReal
    have hnum : k * (B a u + if a then 0 else inheritedSingletonConstant b Cs) ≤ K ^ (u + 1) :=
      (hKB a u hu).trans (le_self_pow₀ hK (Nat.succ_ne_zero u))
    rw [mul_pow]
    calc
      _ = (ρ a * g ^ (u + 1)) * (k * (B a u + if a then 0 else inheritedSingletonConstant b Cs)) := by ring
      _ ≤ (ρ a * g ^ (u + 1)) * K ^ (u + 1) :=
        mul_le_mul_of_nonneg_left hnum (mul_nonneg (hρ a) (pow_nonneg hg _))
      _ = _ := by ring
  rw [← hcast]
  cases l with
  | zero =>
    rw [pow_zero, mul_one]
    cases provider <;> cases tag
    · simpa only [Bool.and_false, Bool.false_eq_true, ite_false, ite_true, localActivity] using hEmpty false
    · simpa only [Bool.and_false, Bool.false_eq_true, ite_false, ite_true, localActivity] using hEmpty false
    · exact (hEmpty false).trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hsmall)
    · simpa only [Bool.and_true, ite_true, localActivity] using hEmpty true
  | succ u =>
    have hp := hPos (tag && provider) u (Nat.le_of_succ_le_succ hl)
    refine hp.trans ?_
    apply mul_le_mul_left
    cases provider <;> cases tag
    · simp [ρ]
    · simp [ρ]
    · simp [ρ]
    · simp only [Bool.and_true, ρ, ite_true]
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hq

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
