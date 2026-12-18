-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftProjection
import TiltedIsing.Impl.RG.SelectedFiniteWindowDensityImage
import Mathlib.Tactic

/-! # Signed projection of the actual UV seed -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem ordered_no_vertices (w : Window) {f : ℕ}
    (η : Fin 0 → Bool) (β : Fin f → Bool × Bool) (o : Slots f 0) :
    ordered w 0 η β o = 0 := by
  classical
  have hf : 0 < f := by
    cases o with
    | inl i => exact Nat.zero_lt_of_lt i.isLt
    | inr i => exact Fin.elim0 i
  have hnum : Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree 0 0)) = 0 := by
    simp [JetKernelOneStepInputSlots, referenceUV_bareDegree]
  have hslot : IsEmpty (ReferenceUVBareSlot 0 0) := by
    change IsEmpty (Fin (Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree 0 0))))
    rw [hnum]
    infer_instance
  have hsel : referenceUV_bareSelections 0 0 f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hext := (Finset.mem_filter.mp hs).2.2
    have hcount : firstTreeRoleCount (referenceUV_bareRole s) .external = 0 := by
      unfold firstTreeRoleCount
      exact Fintype.card_eq_zero
    exact hf.ne' (hext.symm.trans hcount)
  have hattach : (referenceUV_bareSelections 0 0 f).attach = ∅ := by
    rw [hsel]
    simp
  simp [ordered, hattach]

/-- Signed projection of the actual finite-window tree lift, including the average over
all pins before the fermion and source permutation averages. -/
theorem finiteWindow_lift_wrappedProjection (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (hL : 1 ≤ w.L) (hf : Even f) [Fact (0 < w.L)] :
    referenceUV_wrappedCoefficientReanchor w.L o (lift w r η β o).plane =
      (lift w r η β o).torus := by
  apply finiteWindow_lift_wrappedProjection_of_ordered_pin w r η β o hL hf
  intro η' β' j k
  by_cases h : 0 < r + q
  · letI : Nonempty (Fin (r+q)) := ⟨⟨0,h⟩⟩
    rw [ordered_wrapReanchor_of_vertices w r η' β' k j hL,
      ordered_wrapReanchor_of_vertices w r η' β' j j hL]
  · have hr : r = 0 := by omega
    have hq : q = 0 := by omega
    subst r q
    rw [ordered_no_vertices w η' β' k, ordered_no_vertices w η' β' j]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
