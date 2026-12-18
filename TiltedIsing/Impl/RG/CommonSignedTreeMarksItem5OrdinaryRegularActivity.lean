-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRegularSlice

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity
import Mathlib.Tactic

/-! # Canonical dimensionless activities of ordinary recursive slices -/

@[expose] public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5OrdinaryRow

/-- Convert the actual joined regular-child slice to a complete-label
activity. Degrees below two do not occur in the canonical arity sum. -/
noncomputable def regularActivitySlice (A : Item5OrdinaryRow → ENNReal) (κ s : ℝ) :
    (n : ℕ) → (Fin n → JetLeg) → ℝ
  | n + 2, a => (slice A κ s a).toReal
  | 0, _ | 1, _ => 0

/-- Summing the regular complete-label activities in the units of
`sineBranch_count_le_of_labelActivities` recovers the original joined
occurrence mass. This applies to either chronological side and to
the distinguished ordinary restriction with its original tag weights. -/
theorem regularActivitySlice_mass (A : Item5OrdinaryRow → ENNReal) {κ b s : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hA : mass A κ b s s < ⊤) :
    wickSineLabelActivity b s (regularActivitySlice A κ s) = mass A κ b s s := by
  rw [mass_eq_tsum_slices, tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true, zero_add, Nat.succ_ne_zero, ite_false]
  unfold wickSineLabelActivity
  apply tsum_congr
  intro n
  congr 1
  · norm_num [Nat.cast_add, add_assoc]
  · rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro a _
    exact ENNReal.ofReal_toReal (slice_lt_top_of_mass_lt_top A hb hs hA (Nat.succ_ne_zero n) a).ne

end TiltedIsing.Impl.RG.Packet3.Item5OrdinaryRow

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- In the all-regular component of an inherited branch, the canonical
color sum uses the actual marked predecessor and its chronological
siblings. The required tag remains at the chosen child, whether that
child contains the inherited mark or is a different sibling. -/
theorem ordinaryInheritedRegular_count_le_of_joined {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {r : ℕ} (hr : 2 ≤ r) (k p : Fin r) (κ b τ a θ lam : ℝ)
    (hb : 0 < b) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hreserve : a + 4 * θ ≤ 1) :
    let s := infraredScale D.shell j
    let childKeep i (ts : List (Option ℕ)) := i = p → ∃ t ∈ ts, t ∈ tags
    let child i : Item5RemainderSlot → Item5AddressFamily :=
      if i = k then X.addressRemainderChange Y j
      else (if i < k then Y else X).addressRemainder j
    let A i (u : Item5OrdinaryRow) :=
      (child i u.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ (childKeep i))
    let L i := Item5OrdinaryRow.regularActivitySlice (A i) κ s
    (∀ i, Item5OrdinaryRow.mass (A i) κ b s s < ⊤) →
    (∑' d : JetKernelOneStepColorDatum r, ENNReal.ofReal (sineBranchWeight d a θ lam *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * L i (d.degree i + 2) l else 0)) ≤
      ENNReal.ofReal (4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, Item5OrdinaryRow.mass (A i) κ b s s := by
  intro s childKeep child A L hA
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have he i : wickSineLabelActivity b s (L i) = Item5OrdinaryRow.mass (A i) κ b s s :=
    Item5OrdinaryRow.regularActivitySlice_mass (A i) hb hs (hA i)
  have hn (i : Fin r) (f : ℕ) (l : Fin f → JetLeg) : 0 ≤ L i f l := by
    rcases f with _ | _ | f
    · exact le_rfl
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  simpa only [he] using sineBranch_count_le_of_labelActivities hr a θ lam b s ha hθ hlam hb hs
    hreserve L hn (fun i => (he i).symm ▸ hA i)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
