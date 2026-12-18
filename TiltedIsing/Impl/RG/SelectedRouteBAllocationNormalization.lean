-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceSlots
import Mathlib.Tactic

/-! # Ownerwise source factorial normalization for the shape -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG.Packet3

/-- The source-word factorial cancels the route B allocation denominator owner by owner. The
slot owner map is exactly the one used by the selected plane shape. -/
theorem routeBSelectedPlaneShape_sourceFactorialCancellation {n : ℕ}
    {out : Fin n → SelectedPlaneLeg} (e : SourceWord)
    (d : SelectedPlaneShape (m := e.length) out) :
    (e.length.factorial : ℂ) *
        (sourceAllocationFactor (fun k => (d.sourceSlots k).1) : ℂ) =
      ∏ i : Fin (d.r + 1), ((d.sources i).factorial : ℂ) := by
  rw [routeBSelectedPlaneShape_sourceAllocationFactor]
  have hfac : (e.length.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    (e.length.factorial : ℂ) *
        ((e.length.factorial : ℂ)⁻¹ * ∏ i, ((d.sources i).factorial : ℂ)) =
      ((e.length.factorial : ℂ) * (e.length.factorial : ℂ)⁻¹) *
        ∏ i, ((d.sources i).factorial : ℂ) := by ring
    _ = ∏ i, ((d.sources i).factorial : ℂ) := by
      rw [mul_inv_cancel₀ hfac, one_mul]

/-- With the two source occurrences used, ownerwise cancellation leaves the product of
the factorials of each positive vertex's source count, covering both co-located and split marks. -/
theorem routeBSelectedPlaneShape_twoSourceFactorialCancellation {n : ℕ}
    {out : Fin n → SelectedPlaneLeg} (e : SourceWord)
    (d : SelectedPlaneShape (m := e.length) out) (he : e.length = 2) :
    ((2 : ℕ).factorial : ℂ) *
        (sourceAllocationFactor (fun k => (d.sourceSlots k).1) : ℂ) =
      ∏ i : Fin (d.r + 1), ((d.sources i).factorial : ℂ) := by
  simpa [he] using routeBSelectedPlaneShape_sourceFactorialCancellation e d

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
