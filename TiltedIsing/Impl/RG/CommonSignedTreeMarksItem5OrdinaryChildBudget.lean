-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInitialAddressMass

import Mathlib.Tactic

/-! # Ordinary child positions on the joined finite-prefix budget -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- The degree budget of a single specified label is a subseries of
the full ordinary mass. The inequality keeps the field factorial. -/
theorem weighted_slice_le_mass (A : Item5OrdinaryRow → ENNReal) (κ b s : ℝ)
    {n : ℕ} (hn : n ≠ 0) (a : Fin (n + 1) → JetLeg) :
    (ENNReal.ofReal (b ^ (n + 1) * s ^ (((n + 1 : ℕ) : ℝ) / 2 - 2)) *
      ((n + 1).factorial : ENNReal)⁻¹) * slice A κ s a ≤ mass A κ b s s := by
  let W (d : ℕ) := if d = 0 then 0 else
    (ENNReal.ofReal (b ^ (d + 1) * s ^ (((d + 1 : ℕ) : ℝ) / 2 - 2)) *
      ((d + 1).factorial : ENNReal)⁻¹) * ∑' l : Fin (d + 1) → JetLeg, slice A κ s l
  rw [mass_eq_tsum_slices]
  change _ ≤ ∑' d, W d
  refine (mul_le_mul_right (ENNReal.le_tsum a) _).trans ?_
  simpa only [W, hn, ite_false] using (ENNReal.le_tsum (f := W) n)

/-- Finite joined mass gives finiteness of the actual child slice at
every supported complete label without dividing by an activity. -/
theorem slice_lt_top_of_mass_lt_top (A : Item5OrdinaryRow → ENNReal) {κ b s : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hA : mass A κ b s s < ⊤)
    {n : ℕ} (hn : n ≠ 0) (a : Fin (n + 1) → JetLeg) :
    slice A κ s a < ⊤ := by
  let w := ENNReal.ofReal (b ^ (n + 1) * s ^ (((n + 1 : ℕ) : ℝ) / 2 - 2)) *
    ((n + 1).factorial : ENNReal)⁻¹
  have hw : w ≠ 0 := by
    apply mul_ne_zero
    · exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have h := (weighted_slice_le_mass A κ b s hn a).trans_lt hA
  change w * slice A κ s a < ⊤ at h
  by_contra! H
  rw [le_antisymm le_top H, ENNReal.mul_top hw] at h
  exact lt_irrefl _ h

end Item5OrdinaryRow

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- At shell zero the original unmarked or tagged cutoff family gives
finite real position sums on every ordinary complete Wick label. Its
budget is inherited from the actual wide joined endpoint norm. -/
theorem addressRemainder_zero_ordinary_slice_lt_top (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) {κ κWide b τ : ℝ} (keep : List (Option ℕ) → Prop)
    (hb : 0 < b) (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide)
    (hX : wickJoinedNormAt X.ordinary κWide b (infraredScale D.shell 0) < ⊤)
    {n : ℕ} (hn : n ≠ 0) (a : Fin (n + 1) → JetLeg) :
    let s := infraredScale D.shell 0
    Item5OrdinaryRow.slice
      (fun r => (X.addressRemainder 0 r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ s a < ⊤ := by
  classical
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine Item5OrdinaryRow.slice_lt_top_of_mass_lt_top _ hb hs ?_ hn a
  apply (X.addressRemainder_zero_ordinary_mass_le F keep hτ hκ).trans_lt
  split
  · exact hX
  · exact ENNReal.zero_lt_top

/-- The same finite position sum at the literal distinguished initial
switch uses only the joined norm of the signed endpoint difference. -/
theorem addressRemainderChange_zero_ordinary_slice_lt_top (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) {κ κWide b τ : ℝ} (keep : List (Option ℕ) → Prop)
    (hb : 0 < b) (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide)
    (hXY : wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b
      (infraredScale D.shell 0) < ⊤)
    {n : ℕ} (hn : n ≠ 0) (a : Fin (n + 1) → JetLeg) :
    let s := infraredScale D.shell 0
    Item5OrdinaryRow.slice
      (fun r => (X.addressRemainderChange Y 0 r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ s a < ⊤ := by
  classical
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine Item5OrdinaryRow.slice_lt_top_of_mass_lt_top _ hb hs ?_ hn a
  apply (X.addressRemainderChange_zero_ordinary_mass_le Y F keep hτ hκ).trans_lt
  split
  · exact hXY
  · exact ENNReal.zero_lt_top

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
