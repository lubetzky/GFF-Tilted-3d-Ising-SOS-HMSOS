-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedRatio
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRegularActivity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchRegularActivity

/-! # Old predecessor label slices at an empty selected birth -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The same old predecessor cutoff is used for every color restriction.
The tag test remains on the original ordinary occurrences. -/
noncomputable def emptyBirthPredecessorRows {D : KernelChart} (X : Item5PrimitivePrefix D)
    (t : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Item5OrdinaryRow) : ENNReal :=
  (X.addressRemainder t u.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Move the old predecessor of a selected ratio change to the actual
field pivot, without altering its cutoff or segment weights. -/
theorem emptyBirthPredecessor_pinned_sum {D : KernelChart} (X : Item5PrimitivePrefix D)
    (t : ℕ) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) {n : ℕ} (hn : 2 ≤ n) (p : Fin n) (l : Fin n → JetLeg) :
    let s := infraredScale D.shell t
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A := emptyBirthPredecessorRows X t F τ keep
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      (∑' x : {x : Fin n → Pt // x p = 0},
        ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          (X.addressRemainder t ⟨[], n, l, x.val⟩).cutoffMass F w) =
        ENNReal.ofReal (Item5OrdinaryRow.regularActivitySlice A κ s n l) := by
  intro s w A hA
  obtain ⟨d, rfl⟩ : ∃ d, n = (d + 1) + 1 := ⟨n - 2, by omega⟩
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [item5OrdinaryReanchor_weightedTsum p κ s l
    (fun x => (X.addressRemainder t ⟨[], _, l, x⟩).cutoffMass F w)
    (X.addressRemainder_ordinary_recenter t F τ keep l)]
  exact (ENNReal.ofReal_toReal (Item5OrdinaryRow.slice_lt_top_of_mass_lt_top A hb hs hA
    (Nat.succ_ne_zero d) l).ne).symm

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
