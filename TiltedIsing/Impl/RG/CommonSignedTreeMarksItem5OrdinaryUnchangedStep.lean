-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInheritedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport

/-! # The one-sided ordinary step on the common cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The identity contribution of the current prescribed ordinary local
on the original cutoff, before the fixed sampler. -/
@[expose] noncomputable def ordinaryLocalCarryMass (X : Item5PrimitivePrefix D)
    (j : ℕ) (keep : List (Option ℕ) → Prop) (r : Item5OrdinaryRow) : ENNReal :=
  let H : Hist j := fun i => X.history i.val
  letI keepDecidable : Decidable (keep [some j]) := Classical.propDecidable _
  if j = 0 ∨ ¬ keep [some j] then 0 else
    ‖(Item5CenteredState.localState D).prepared H (X.source j) [] (r.1 + 1)
      r.2.1 r.2.2.val‖ₑ

/-- The original ordinary field occurrences separate into inherited
identity carry, the prescribed local identity, and all Wick rows.
The local identity is selected by its own shell tag. -/
theorem addressField_ordinary_cutoffMass_eq (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hz : (X.history 0).2 = 0) (r : Item5OrdinaryRow) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A := X.addressRemainder j
    (X.addressField j r.slot A).cutoffMass F w =
      ((A r.slot).scale ((1 + (X.history j).2)⁻¹ ^ ((r.1 + 1) / 2))).cutoffMass F w +
        (X.ordinaryLocalCarryMass j keep r + (X.addressFieldRows j r.slot A).cutoffMass F w) := by
  classical
  intro w A
  rw [addressField, Item5AddressFamily.cutoffMass_bind, Fintype.sum_bool, add_comm]
  change (Item5CarryPart.addressFamily (fun i : Fin (j + 1) => X.history i.val)
    (X.source j) r.slot A).cutoffMass F w + _ = _
  rw [Item5CarryPart.addressFamily, Item5AddressFamily.cutoffMass_bind, Fintype.sum_sum_type]
  have hl :
      (let B := Item5AddressFamily.single ((Item5CenteredState.localState D).prepared
          (fun i : Fin (j + 1) => X.history i.val) (X.source j)
          [] (r.1 + 1) r.2.1 r.2.2.val)
        if [] = ([] : SourceWord) ∧ j ≠ 0 then B.atOrdinaryEndpoint (some j) else B).cutoffMass F w =
      X.ordinaryLocalCarryMass j keep r := by
    let h : [] = ([] : SourceWord) := rfl
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_right (show ¬ ([] = ([] : SourceWord) ∧ (0 : ℕ) ≠ 0) from fun hh => hh.2 rfl)]
      have hzero := item5_prepared_local_ordinary_zero D
        (fun i : Fin 1 => X.history i.val) hz (X.source 0) (r.1 + 1) r.2.1 r.2.2.val
      rw [hzero]
      simp only [ordinaryLocalCarryMass, true_or, ite_true, Item5AddressFamily.cutoffMass,
        Item5AddressFamily.single, enorm_zero, zero_mul, Finset.sum_const_zero]
    · rw [ite_eq_left ⟨h, hj⟩]
      by_cases hk : keep [some j] <;>
        simp only [hj, hk, not_true_eq_false, not_false_eq_true, or_false, or_true,
          ite_false, ite_true, ordinaryLocalCarryMass, Item5AddressFamily.cutoffMass,
          Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint, Fintype.sum_unique,
          w, Item5AddressFamily.allSegmentsWeight, List.length_nil, Finset.univ_eq_empty,
          Finset.sum_empty, add_zero, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  simp only [Fintype.sum_unique]
  rw [add_assoc]
  congr 2

/-- At positive depth only the prescribed local identity and Wick rows
use the low sampler columns. The normalized inherited identity keeps
its separate dyadic reserve on the original cutoff. -/
theorem addressRemainder_ordinary_step_le_of_nonCarry (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hv : D.sampler.Valid D.shell (j + 2)) (κ b Ctrim : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hz₀ : (X.history 0).2 = 0) (hz : ‖(X.history (j + 1)).2‖ ≤ 1 / 96) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A := X.addressRemainder (j + 1)
    let N (r : Item5OrdinaryRow) := (A r.slot).cutoffMass F w
    let W (r : Item5OrdinaryRow) := (X.addressFieldRows (j + 1) r.slot A).cutoffMass F w
    (∀ f : Item5OrdinaryRow → ENNReal,
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) f) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass f κ b s t) →
    Item5OrdinaryRow.mass (fun r => (X.addressRemainder (j + 2) r.slot).cutoffMass F w) κ b t t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * Item5OrdinaryRow.mass N κ b s s +
        Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1)
          (X.ordinaryLocalCarryMass (j + 1) keep)) κ b t t +
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass W κ b s t := by
  intro s t w A N W htrim
  let B (r : Item5OrdinaryRow) :=
    ((A r.slot).scale ((1 + (X.history (j + 1)).2)⁻¹ ^ ((r.1 + 1) / 2))).cutoffMass F w
  let L := X.ordinaryLocalCarryMass (j + 1) keep
  have he (r : Item5OrdinaryRow) :
      (X.addressField (j + 1) r.slot A).cutoffMass F w = B r + (L r + W r) :=
    X.addressField_ordinary_cutoffMass_eq (j + 1) F τ keep hz₀ r
  have hpre :
      (fun r => (X.addressField (j + 1) r.slot A).cutoffMass F w) =
        fun r => B r + (L r + W r) := funext he
  have hout (r : Item5OrdinaryRow) :
      (X.addressRemainder (j + 2) r.slot).cutoffMass F w =
        Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) B r +
          (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) L r +
            Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) W r) := by
    rw [X.addressRemainder_succ_ordinary_cutoffMass, hpre, ordinaryProbeMass_add, ordinaryProbeMass_add]
  rw [funext hout, Item5OrdinaryRow.mass_add, Item5OrdinaryRow.mass_add, add_assoc]
  exact add_le_add (X.addressRemainder_ordinary_inheritedCarry_mass j F w hv κ b hκ hb hz)
    (add_le_add le_rfl (htrim W))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
