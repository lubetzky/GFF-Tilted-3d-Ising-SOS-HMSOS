-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor
public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-!
# Exact Fubini coordinates of a marked input vertex

The marked word retains its original occurrences. The outside words
and the marked labels and positions are independent coordinates,
including in the presence of repeated labels or lattice positions.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Split the complete configuration into the other vertex words and
the actual marked input word. -/
@[expose] noncomputable def jetWickMarkedCoordinates
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s)
    {L X : Type*} :
    (Fin N → L × X) ≃
      ((j : {j : Fin s // j ≠ i}) → Fin (a.words j.val).length → L × X) ×
      ((Fin (a.words i).length → L) × (Fin (a.words i).length → X)) :=
  (jetKernelOneStepWordEquiv a (L × X)).trans
    ((Equiv.piSplitAt i (fun j => Fin (a.words j).length → L × X)).trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
        { toFun := fun v => (fun j => (v j).1, fun j => (v j).2)
          invFun := fun v j => (v.1 j, v.2 j)
          left_inv := by intro v; funext j; rfl
          right_inv := by intro v; rfl })))

/-- The original marked vertex labels and positions are obtained in
their original order, via the datum's actual word slots. -/
theorem jetWickMarkedCoordinates_marked
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s)
    {L X : Type*} (v : Fin N → L × X) (j : Fin (a.words i).length) :
    (((jetWickMarkedCoordinates a i) v).2.1 j,
        ((jetWickMarkedCoordinates a i) v).2.2 j) =
      v ((a.words i).get j) := rfl

/-- In marked coordinates the Fubini identity evaluates one full low
form. The outside index can also retain the splitting sites of lines
whose two occurrences are on the marked vertex. -/
theorem jetWick_marked_coordinates_fubini
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ}
    {Z A : Type*} (d : ℕ)
    (e : A ≃ Z × ((Fin (d + 2) → JetLeg) × (Fin (d + 2) → ℤ × ℤ)))
    (c : Z → ℂ) (φ : Z → JetLowFamily R (d + 2))
    (F : A → ℂ)
    (hF : ∀ z w x, F (e.symm (z, w, x)) =
      c z * (K.value (d + 2) w x * ∏ j, (φ z).jetValue j (w j) (x j)))
    (h : Summable (fun v => ‖F v‖)) :
    (∑' v, F v) = (Nat.factorial (d + 2) : ℂ) * ∑' z, c z * K.lowForm d (φ z) := by
  rw [← e.symm.tsum_eq F]
  have hh := h.comp_injective e.symm.injective
  have he (v : Z × ((Fin (d + 2) → JetLeg) × (Fin (d + 2) → ℤ × ℤ))) :
      F (e.symm v) = c v.1 * (K.value (d + 2) v.2.1 v.2.2 *
        ∏ j, (φ v.1).jetValue j (v.2.1 j) (v.2.2 j)) := hF v.1 v.2.1 v.2.2
  simp_rw [he]
  refine jetKernelOneStep_fullForm_slice_fubini K d c φ ?_
  simpa only [Function.comp_def, he] using hh

end TiltedIsing.Impl.RG
