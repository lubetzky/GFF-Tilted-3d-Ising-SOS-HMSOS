-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ChronologicalAddresses
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SelectedChild

import Mathlib.Tactic

/-! # The selected Wick row on the actual recursively allocated children -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The finite child value at an allocation address retains the mask,
the full ordered subword and the complete field label in its own
occurrence slots. This definition is used for empty subwords too. -/
noncomputable def jointFiniteAllocatedChild {r q n : ℕ} (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin (r + 1)) : ℂ :=
  sourceRGRawMaskedInput a mask (fun _ => B.jointFiniteInput F j (subword e owner i)) i
    (fun k => (z ((a.words i).get k)).1) (fun k => (z ((a.words i).get k)).2)

/-- Above a chronological birth, the integrand at a complete finite
allocation address has exactly its inherited child summands. The
old/new choice on other children is the choice of the original ordered
product telescope. -/
theorem jointFiniteAllocatedRow_cursor_inherited {r q n : ℕ} (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    (z : Fin (q + q) → JetLeg × Pt) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let old := X.replaceBefore Y t
    let new := X.replaceBefore Y (t + 1)
    let pos := jetKernelOneStepOccurrences z α x
    let K := old.jointFiniteAllocatedChild F j a mask e owner pos
    let K' := new.jointFiniteAllocatedChild F j a mask e owner pos
    let C := jetKernelOneStepCovariance (X.paired j).value z
    item5WickDifference a h u (jetKernelOneStepCovariance (old.paired j).value z)
        (jetKernelOneStepCovariance (new.paired j).value z) K K' =
      ∑ i, item5WickChildChange a h u C K K' i := by
  intro old new pos K K' C
  have ho : old.paired j = X.paired j := ite_eq_right (by omega)
  have hn : new.paired j = X.paired j := ite_eq_right (by omega)
  rw [ho, hn]
  exact item5_wickDifference_same_covariance a h u C K K'

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
