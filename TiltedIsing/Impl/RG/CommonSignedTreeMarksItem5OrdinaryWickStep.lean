-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPositiveShell

import Mathlib.Tactic

/-! # Assembly of the inherited ordinary induction from its Wick sums -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The two arity parts are exactly the absolute address sum of the
ordinary Wick field. Both parts use the original finite window. -/
theorem ordinaryWickMarkMass_add_eq {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryWickMarkMass Y F j true κ b τ keep +
        X.ordinaryWickMarkMass Y F j false κ b τ keep =
      Item5OrdinaryRow.mass (fun r =>
        (X.addressFieldMarks Y j r.slot (X.addressRemainder j)
          (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w) κ b s t := by
  intro s t w
  unfold ordinaryWickMarkMass
  rw [← Item5OrdinaryRow.mass_add]
  apply congrArg (fun A => Item5OrdinaryRow.mass A κ b s t)
  funext r
  rw [addressFieldMarks, Item5AddressFamily.cutoffMass_bind]
  simp_rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  rw [← mul_add]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases decide (i.1.siblings = 0) <;> simp <;> rfl

/-- Conditional inherited induction on the actual finite mixed
prefix. The named input prices the two Wick sums within the slack
between the direct carry and the required inherited rate. -/
theorem addressRemainderChange_ordinary_induction_of_wickMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hv : D.sampler.Valid D.shell (j + 2)) (κ b Ctrim E : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 / 96)
    (hh : X.history (j + 1) = Y.history (j + 1)) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w
    ∀ (_htrim : ∀ f : Item5OrdinaryRow → ENNReal,
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) f) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass f κ b s t)
    (_hIH : Item5OrdinaryRow.mass A κ b s s ≤ ENNReal.ofReal E)
    (hWickMass : ENNReal.ofReal Ctrim *
      (X.ordinaryWickMarkMass Y F (j + 1) true κ b τ keep +
        X.ordinaryWickMarkMass Y F (j + 1) false κ b τ keep) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) * E)),
    Item5OrdinaryRow.mass
      (fun r => (X.addressRemainderChange Y (j + 2) r.slot).cutoffMass F w) κ b t t ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * E) := by
  intro s t w A htrim hIH hWickMass
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let ϑ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hcc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hGap : 0 ≤ ϑ - c := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  refine (X.addressRemainderChange_ordinary_inherited_step Y j F τ keep hv κ b Ctrim
    hκ hb hz hh htrim).trans ?_
  rw [← X.ordinaryWickMarkMass_add_eq Y F (j + 1) κ b τ keep]
  refine (add_le_add (mul_le_mul_right hIH _) hWickMass).trans_eq ?_
  change ENNReal.ofReal c * ENNReal.ofReal E + ENNReal.ofReal ((ϑ - c) * E) = _
  rw [← ENNReal.ofReal_mul hcc, ← ENNReal.ofReal_add (mul_nonneg hcc hE) (mul_nonneg hGap hE)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
