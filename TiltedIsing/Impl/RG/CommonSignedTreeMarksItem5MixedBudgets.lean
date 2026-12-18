-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

/-! # Primitive budgets on the chronological mixed prefixes

The switches use independent old-unit covariances. The incoming ratio
and covariance switch together, before the single conversion to prepared
units. This transports the primitive budgets to the
actual cursors of the finite signed reconstruction.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

/-- Switch the endpoint first and take the complete primitive table entry
from the new side strictly before the cursor. -/
def replaceBefore (X Y : Item5PrescribedExpansion D) (t : ℕ) :
    Item5PrescribedExpansion D where
  ordinary := Y.ordinary
  initial := Y.initial
  history i := if i < t then Y.history i else X.history i
  source i := if i < t then Y.source i else X.source i
  oldPair i := if i < t then Y.oldPair i else X.oldPair i
  outgoing i := if i < t then Y.outgoing i else X.outgoing i

/-- Prepared units commute with the simultaneous history and old-unit
covariance switch, giving exactly the cursor evaluated by the address family. -/
theorem toPrimitive_replaceBefore (X Y : Item5PrescribedExpansion D) (t : ℕ) :
    (X.replaceBefore Y t).toPrimitive = X.toPrimitive.replaceBefore Y.toPrimitive t := by
  have hp (i : ℕ) :
      rescalePairing (if i < t then Y.oldPair i else X.oldPair i)
        (1 + (if i < t then Y.history i else X.history i).2) =
      if i < t then rescalePairing (Y.oldPair i) (1 + (Y.history i).2)
        else rescalePairing (X.oldPair i) (1 + (X.history i).2) := by
    by_cases hi : i < t <;> simp only [hi, ite_true, ite_false]
  unfold Item5PrescribedExpansion.replaceBefore toPrimitive Item5PrimitivePrefix.replaceBefore
  simp only [hp]

/-- Every chronological cursor retains the original wide endpoint and
shell bounds. No bound on a prepared child is assumed here. -/
theorem admissible_replaceBefore {X Y : Item5PrescribedExpansion D}
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J) (t : ℕ) :
    (X.replaceBefore Y t).Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J := by
  obtain ⟨hx₀, _, _, _, _, _, hx⟩ := hX
  obtain ⟨hy₀, hYOrd, hLaw, hSym, hTrans, hEnd, hy⟩ := hY
  refine ⟨?_, hYOrd, hLaw, hSym, hTrans, hEnd, ?_⟩
  · by_cases h : 0 < t
    · simpa only [replaceBefore, h, ite_true] using hy₀
    · simpa only [replaceBefore, h, ite_false] using hx₀
  · intro i hi
    by_cases ht : i < t
    · simpa only [replaceBefore, ht, ite_true] using hy i hi
    · simpa only [replaceBefore, ht, ite_false] using hx i hi

/-- A selected untouched ordinary endpoint keeps its own activity on
each mixed prefix, even when that activity is zero. -/
theorem ordinaryEndpointBudget_replaceBefore {X Y : Item5PrescribedExpansion D}
    {κ b q : ℝ} {J : ℕ} {tags : Set (Option ℕ)}
    (hX : X.OrdinaryEndpointBudget κ b J tags q)
    (hY : Y.OrdinaryEndpointBudget κ b J tags q) (t : ℕ) :
    (X.replaceBefore Y t).OrdinaryEndpointBudget κ b J tags q := by
  refine ⟨hY.1, ?_⟩
  intro i hi hTag
  by_cases ht : i < t
  · simpa only [replaceBefore, ht, ite_true] using hY.2 i hi hTag
  · simpa only [replaceBefore, ht, ite_false] using hX.2 i hi hTag

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
