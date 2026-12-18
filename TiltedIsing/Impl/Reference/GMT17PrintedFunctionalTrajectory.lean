-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacement
public import TiltedIsing.Impl.Reference.GMT17PrintedTrajectory
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalTreeValue
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalStep
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalHasPrintedTrajectory
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # The printed flow with a functional whole-tree value -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

namespace Functional

theorem treeValue_eq_tsum_placedTreeTest (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (d : ℕ) (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) :
    treeValue a j s d τ q = ∑' p, placedTreeTest a j s d τ q p := by
  cases j with
  | zero => rfl
  | succ j =>
    rcases τ with h | tree
    · have he := h.down
      subst d
      cases h
      let v := localQuartic (j + 2) (s (Fin.last _)).1 1 q
      change v = ∑' _ : Unit, v
      exact (hasSum_single () (f := fun _ : Unit => v) fun p hp =>
        False.elim (hp (Subsingleton.elim _ _))).tsum_eq.symm
    · rfl

/-- The functional value is the relational value at each guarded
history, by the internal placement theorem. -/
theorem treeValue_correct {a j s d τ q}
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) :
    TreeValue a j s d τ q (treeValue a j s d τ q) := by
  rw [treeValue_eq_tsum_placedTreeTest]
  exact treeValue_iff_hasSum_placedTreeTest.mpr
    ⟨hD, (Summable.of_norm (treePlacement_summable_at a j s hZ hD d τ q).1).hasSum⟩

theorem treeValue_eq_of_relational {a j s d τ q t} (h : TreeValue a j s d τ q t) :
    t = treeValue a j s d τ q := by
  rw [treeValue_eq_tsum_placedTreeTest]
  exact (treeValue_iff_hasSum_placedTreeTest.mp h).2.tsum_eq.symm

private theorem relationalStep_dressingDefined {a j s U} (h : GMT17Printed.Step a j s U) :
    ∀ i : Fin (j + 1), dressingDefined i.val (s i).2 := by
  let q : Probe (j + 1) 4 :=
    ⟨fun _ => 0, fun _ => ⟨fun _ => 0, contDiff_const, by simp⟩⟩
  obtain ⟨t, ht, _⟩ := h 1 q
  cases j with
  | zero => exact (ht (GN.bareEndpoint 1 .plaquette)).1
  | succ j => exact (ht (GN.trivial j)).1

/-- Under the normalization guard, both formulations of the printed
step give precisely the same tested successor. -/
theorem step_iff_relational {a j s U} (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0) :
    Step a j s U ↔ GMT17Printed.Step a j s U := by
  constructor
  · intro h d q
    exact ⟨fun τ => treeValue a j s d τ q, fun τ => treeValue_correct hZ h.1, h.2 d q⟩
  · intro h
    refine ⟨relationalStep_dressingDefined h, fun d q => ?_⟩
    obtain ⟨t, ht, hs⟩ := h d q
    exact hs.congr_fun fun τ => (treeValue_eq_of_relational (ht τ)).symm

/-- The equivalence of the two definitions holds for the whole tested
trajectory, including the readouts and the initialized bare action. -/
theorem hasPrintedTrajectory_iff_relational {a w} :
    HasPrintedTrajectory a w ↔ GMT17Printed.HasPrintedTrajectory a w := by
  constructor
  · rintro ⟨V, ell, z, h₀, h⟩
    refine ⟨V, ell, z, h₀, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1, ?_⟩⟩
    exact (step_iff_relational (fun i => (h i.val).2.1)).mp (h j).2.2.2
  · rintro ⟨V, ell, z, h₀, h⟩
    refine ⟨V, ell, z, h₀, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1, ?_⟩⟩
    exact (step_iff_relational (fun i => (h i.val).2.1)).mpr (h j).2.2.2

theorem Step.unique {a j s U U'} (h : Step a j s U) (h' : Step a j s U') : U = U' :=
  funext fun d => funext fun q => (h.2 d q).unique (h'.2 d q)

theorem HasPrintedTrajectory.unique {a w w'} (h : HasPrintedTrajectory a w)
    (h' : HasPrintedTrajectory a w') : w = w' :=
  (hasPrintedTrajectory_iff_relational.mp h).unique (hasPrintedTrajectory_iff_relational.mp h')

theorem hasPrintedTrajectory_zero : HasPrintedTrajectory 0 (fun _ => 0) :=
  hasPrintedTrajectory_iff_relational.mpr GMT17Printed.hasPrintedTrajectory_zero

end Functional

end TiltedIsing.Impl.Reference.GMT17Printed
