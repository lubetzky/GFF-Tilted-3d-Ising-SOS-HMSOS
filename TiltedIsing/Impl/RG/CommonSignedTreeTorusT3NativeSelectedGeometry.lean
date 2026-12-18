-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffVertex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.Tactic

/-! # Selected-line geometry of a native quotient production vertex -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

namespace PhysicalT3CutoffVertex

variable {s q n : ℕ} {a : GaussianOccurrenceFamily (Fin s) (q + q + n)}
  {word : SourceWord} {S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ))}
  {α : Fin n → JetLeg} {x : Fin n → ℤ × ℤ}

/-- Read either an integrated or a retained occurrence at its original child slot. -/
@[expose] noncomputable def occurrence (v : PhysicalT3CutoffVertex a word S α x)
    (j : Fin (q + q + n)) : JetLeg × (ℤ × ℤ) :=
  v.children (a.owner j) (a.wordSlot j)

/-- The original black Wick slot used at a selected deletion. -/
@[expose] noncomputable def selectedBlackSlot (v : PhysicalT3CutoffVertex a word S α x)
    (j : Fin v.history.1.val.toList.length) : Fin (q + q + n) :=
  Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding v.history.2.val j))

/-- The original white Wick slot used at the same selected deletion. -/
@[expose] noncomputable def selectedWhiteSlot (v : PhysicalT3CutoffVertex a word S α x)
    (j : Fin v.history.1.val.toList.length) : Fin (q + q + n) :=
  Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding v.history.2.val j))

/-- Output slot `i` is inherited from the inverse alternation of the native retained slots. -/
@[expose] def retainedSlot (v : PhysicalT3CutoffVertex a word S α x) (i : Fin n) :
    Fin (q + q + n) :=
  Fin.natAdd (q + q) (v.permutation.symm i)

/-- The inherited occurrence has the actual output label and position.
Its primitive reference is still read through its original child owner and slot. -/
theorem occurrence_retainedSlot (v : PhysicalT3CutoffVertex a word S α x) (i : Fin n) :
    v.occurrence (v.retainedSlot i) = (α i, x i) := by
  simpa only [occurrence, retainedSlot, Equiv.apply_symm_apply] using
    v.retained_eq (v.permutation.symm i)

/-- Every covariance entry, including the residual block, reads the
same original child owner and slot on each side. -/
theorem covariance_eq_occurrences
    (v : PhysicalT3CutoffVertex a word S α x)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (i j : Fin q) :
    jetKernelOneStepCovariance g v.internal.val i j =
      g (v.occurrence (Fin.castAdd n (Fin.castAdd q i)))
        (v.occurrence (Fin.castAdd n (Fin.natAdd q j))) := rfl

/-- The positions used for the length split are the positions in the native
covariance at that deletion. The same `occurrence` map applies to residual pairs. -/
theorem selectedCovariance_eq_occurrences
    (v : PhysicalT3CutoffVertex a word S α x)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (j : Fin v.history.1.val.toList.length) :
    jetKernelOneStepCovariance g v.internal.val
      (jetKernelOneStepHistoryBlackEmbedding v.history.2.val j)
      (jetKernelOneStepHistoryWhiteEmbedding v.history.2.val j) =
    g (v.occurrence (v.selectedBlackSlot j)) (v.occurrence (v.selectedWhiteSlot j)) :=
  v.covariance_eq_occurrences g _ _

/-- Convert the native site coordinates to lattice coordinates before measuring
the selected line. Each selected deletion contributes exactly one line. -/
@[expose] noncomputable def selectedDisplacement (v : PhysicalT3CutoffVertex a word S α x)
    (j : Fin v.history.1.val.toList.length) : HexCoord :=
  torusFirstStepModeCoordinates.symm (v.occurrence (v.selectedBlackSlot j)).2 -
    torusFirstStepModeCoordinates.symm (v.occurrence (v.selectedWhiteSlot j)).2

/-- The torus contribution to total tree length uses one canonical shortest
representative per native line. There is no independent torus image index here. -/
@[expose] noncomputable def shortestSelectedLength (v : PhysicalT3CutoffVertex a word S α x)
    (T : RGTorusShape) : ℝ :=
  ∑ j : Fin v.history.1.val.toList.length,
    let z := v.selectedDisplacement j
    momentumNorm (rgIntegerDisplacement
      (z + (vacuumTreeShortestShift (rgPeriodLattice T.basis) z).val))

/-- The selected lines are added to all child lengths before the split. In
particular even a pairless carry preserves the length inherited from its child. -/
@[expose] noncomputable def nestedShortestLength (v : PhysicalT3CutoffVertex a word S α x)
    (T : RGTorusShape) (childLength : Fin s → ℝ) : ℝ :=
  (∑ i, childLength i) + v.shortestSelectedLength T

/-- Below the threshold for the entire occurrence, each nonnegative child
length is below the threshold too. The test is on the total. -/
theorem childLength_lt_of_nestedShortestLength_lt
    (v : PhysicalT3CutoffVertex a word S α x) (T : RGTorusShape)
    (childLength : Fin s → ℝ) (hn : ∀ i, 0 ≤ childLength i) (i : Fin s)
    (h : v.nestedShortestLength T childLength < vacuumTreeSystole T / 4) :
    childLength i < vacuumTreeSystole T / 4 := by
  have hl : childLength i ≤ ∑ j, childLength j :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hs : 0 ≤ v.shortestSelectedLength T :=
    Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
  exact (hl.trans (le_add_of_nonneg_right hs)).trans_lt h

/-- Two child lengths can force the whole native address into the long class,
regardless of how short each one is in isolation. -/
theorem le_nestedShortestLength_of_two_children
    (v : PhysicalT3CutoffVertex a word S α x) (T : RGTorusShape)
    (childLength : Fin s → ℝ) (hn : ∀ i, 0 ≤ childLength i)
    {i j : Fin s} (hij : i ≠ j)
    (h : vacuumTreeSystole T / 4 ≤ childLength i + childLength j) :
    vacuumTreeSystole T / 4 ≤ v.nestedShortestLength T childLength := by
  classical
  have hs : 0 ≤ v.shortestSelectedLength T :=
    Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
  have hsubset : ({i,j} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := childLength) hsubset (fun k _ _ => hn k)
  rw [Finset.sum_pair hij] at hle
  exact h.trans (hle.trans (le_add_of_nonneg_right hs))

end PhysicalT3CutoffVertex

end TiltedIsing.Impl.RG.Packet3
