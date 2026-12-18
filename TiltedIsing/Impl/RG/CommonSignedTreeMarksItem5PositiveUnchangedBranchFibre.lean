-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchCover

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchProbe

/-! # The original untouched cutoff as fibres of rooted columns -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedColumn

variable {D : KernelChart}

/-- At a rooted column read the original positive row with the same
common cutoff. The joined path charge and the tag are in the supplied weight. -/
noncomputable def row {X : Item5PrimitivePrefix D} {j m : ℕ}
    {pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length}
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (v : Item5UntouchedRootedColumn X j m pivot) : ENNReal :=
  item5RelativeOccurrenceRow (X.unchangedWickAddresses j false) (X.unchangedWickTransport j m)
    F w κ b s t u v.original

private theorem original_row_eq_zero_of_excluded (X : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (a : Item5RelativeSourceSlot m)
    (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) :
    let p := ((a.atAnchor 0).exteriorProbe D π).slot
    ∀ v : Item5PrimitivePrefix.fieldRowsIx X j (X.addressRemainder j) p,
      v.1 ∉ Item5PrimitivePrefix.untouchedBranchWindow D j p F →
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j false) (X.unchangedWickTransport j m)
        F w κ b s t u ⟨a, ⟨π, v⟩⟩ = 0 := by
  intro p v hv
  have hrow := X.relativeUnchangedBranchRow_original_probe j m a u F w κ b s t π v
  have hz := X.untouchedBranchProbe_translate_zero j p u v F w (a.weight κ b s t u) hv
  have join {l g x : ENNReal} (hr : l = g * x) (hx : x = 0) : l = 0 := by
    rw [hr, hx, mul_zero]
  with_reducible exact join hrow hz

/-- The original retained label and its actual recursive indices
are hit by a rooted column on the same cutoff. -/
theorem exists_original_of_selected (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (a : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) :
    let p := ((a.atAnchor 0).exteriorProbe D π).slot
    ∀ v : Item5PrimitivePrefix.fieldRowsIx X j (X.addressRemainder j) p,
      v.1 ∈ Item5PrimitivePrefix.untouchedBranchWindow D j p F →
      ∃ c : Item5UntouchedRootedColumn X j m pivot, c.original = ⟨a, ⟨π, v⟩⟩ := by
  intro p v hv
  obtain ⟨r, d, b, i, hb⟩ := X.untouchedBranch_exists_column_of_selected j m F a π v hv
  let E := Item5UntouchedBranchLabel.rootedEquiv (a := d.family) (m := m) (u := 0) (pivot r d)
  let e : (Σ b : Item5UntouchedRootedLabel d.family m (pivot r d), ((E.symm b).children X j d).Ix) ≃
      (Σ b : Item5UntouchedBranchLabel d.family m 0, (b.children X j d).Ix) :=
    Equiv.sigmaCongrLeft (β := fun b => (b.children X j d).Ix) E.symm
  let c := e.symm ⟨b, i⟩
  refine ⟨⟨r, d, c⟩, ?_⟩
  have h := congrArg
    (fun (p : Σ b : Item5UntouchedBranchLabel d.family m 0, (b.children X j d).Ix) =>
      p.1.originalColumn X j d p.2) (e.apply_symm_apply ⟨b, i⟩)
  exact h.trans hb

/-- Every original untouched branch occurrence is dominated by its
fibre of rooted columns, simultaneously for every absolute anchor.
Rows removed by the complete-label gate vanish on the same cutoff. -/
theorem original_row_le_fibre (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.unchangedWickAddresses j false
    ∀ (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow A (X.unchangedWickTransport j m) F w κ b s t u a ≤
        ∑' v : {v : Item5UntouchedRootedColumn X j m pivot // v.original = a},
          row F w κ b s t u v.val := by
  intro A u a
  rcases a with ⟨a, π, v⟩
  let p := ((a.atAnchor 0).exteriorProbe D π).slot
  by_cases hv : v.1 ∈ Item5PrimitivePrefix.untouchedBranchWindow D j p F
  · obtain ⟨c, hc⟩ := exists_original_of_selected X j m pivot F a π v hv
    have h := ENNReal.le_tsum
      (f := fun k : {k : Item5UntouchedRootedColumn X j m pivot // k.original = ⟨a, ⟨π, v⟩⟩} =>
        row F w κ b s t u k.val) ⟨c, hc⟩
    unfold row at h
    rw [hc] at h
    exact h
  · exact (original_row_eq_zero_of_excluded X j m F w κ b s t u a π v hv).trans_le zero_le

/-- A rooted envelope descends to the original untouched cutoff with
the identical cap and absolute segment weight. -/
theorem original_env_of_rooted (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (cap : ENNReal)
    (h : Env (row (X := X) (j := j) (m := m) (pivot := pivot) F w κ b s t) cap) :
    Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
      (X.unchangedWickTransport j m) F w κ b s t) cap :=
  h.fiber original (original_row_le_fibre X j m pivot F w κ b s t)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedColumn
