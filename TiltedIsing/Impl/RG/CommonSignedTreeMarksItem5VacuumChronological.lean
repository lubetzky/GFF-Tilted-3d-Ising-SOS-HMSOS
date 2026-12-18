-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedScalarProjection

import Mathlib.Tactic

/-! # The scalar projection of the chronological short-memory sum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- Sum the individual switch estimates at their observation shell. The
initial switch and shell-zero primitive switch are separate summands with the
same memory exponent. The fixed-position path and tag come from the original
chronological addresses. -/
theorem weightedScalar_le_of_pinnedSwitchMemory
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    {κ b τ C η aIn q : ℝ} (a : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (haIn : 0 ≤ aIn) (ha : ∀ k ≤ j, 0 ≤ a k)
    (tag : Bool) (tags : Set (Option ℕ))
    (keep : ∀ o : Item5Observation, (addressChronological X Y j o).Ix → Prop)
    (path : ∀ o : Item5Observation, (addressChronological X Y j o).ConnectingSegments)
    (hkeep : ∀ o i, keep o i → tag = true →
      ∃ k ∈ (addressChronological X Y j o).ordinaryEndpoints i, k ∈ tags) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let old (i : Option (Fin (j + 1))) := i.elim X (fun k => X.replaceBefore Y k.val)
    let new (i : Option (Fin (j + 1))) := X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
    let select (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    let w := Item5AddressFamily.allSegmentsWeight D τ select
    let G := (2 : ℝ) ^ ((m + 1 : ℕ) * η * j)
    let activity : ℝ := if tag then q else 1
    (∀ (i : Option (Fin (j + 1))) u,
      (∑' e : Item5PinnedSources m u,
        vacuumWeight (12 * κ) s t e.val *
          (addressScalar (old i) (new i) j (e.val 0, List.ofFn (e.val ∘ Fin.succ))).cutoffMass F w)
      ≤ ENNReal.ofReal (C * (activity * G *
        (i.elim aIn (fun k => a k.val) * memory (1 / 4) j (i.elim 0 Fin.val))))) →
    jointSectorMass (kernel (fun o => ((addressChronological X Y j o).markedMass
      D F τ (keep o) (path o) : ℂ)) 0) κ b t 0 m ≤
      ENNReal.ofReal (activity * C * G * activities j (1 / 4) aIn a) := by
  intro s t old new select w G activity h
  let cost (i : Option (Fin (j + 1))) := i.elim aIn (fun k => a k.val)
  let age (i : Option (Fin (j + 1))) := memory (1 / 4) j (i.elim 0 Fin.val)
  let cap (i : Option (Fin (j + 1))) := ENNReal.ofReal (C * (activity * G * (cost i * age i)))
  have hact : 0 ≤ activity := by cases tag <;> simp [activity, hq]
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hcost (i : Option (Fin (j + 1))) : 0 ≤ cost i := by
    cases i with
    | none => exact haIn
    | some k => exact ha k (Nat.le_of_lt_succ k.isLt)
  have hage (i : Option (Fin (j + 1))) : 0 ≤ age i := by dsimp [age, memory]; positivity
  have hn (i : Option (Fin (j + 1))) : 0 ≤ C * (activity * G * (cost i * age i)) :=
    mul_nonneg hC (mul_nonneg (mul_nonneg hact hG) (mul_nonneg (hcost i) (hage i)))
  refine (weightedScalar_le_of_pinnedSwitchBounds X Y j m F hκ hτ select keep path hkeep cap h).trans ?_
  have hsum : (∑ i, cost i * age i) = activities j (1 / 4) aIn a := by
    rw [Fintype.sum_option]
    change aIn * memory (1 / 4) j 0 + ∑ k : Fin (j + 1), a k.val * memory (1 / 4) j k.val = _
    simp only [activities, mul_comm (a _) (memory _ _ _)]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => memory (1 / 4) j k * a k)]
  rw [show ∑ i, cap i = ENNReal.ofReal (∑ i, C * (activity * G * (cost i * age i))) from
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)).symm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

end TiltedIsing.Impl.RG.Packet3.Item5Observation
