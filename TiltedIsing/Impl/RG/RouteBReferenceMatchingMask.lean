-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchingLabels

/-! # The original colour mask on the fixed vacuum matching -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The labels of each matched line still satisfy the original
child-word colour mask after both fast blocks have been relabelled.
This records the mask in original field order. -/
theorem maskAtPick_of_relabel {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2) (v : Fin (s.r+1)) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let β := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4)
    (A.words v).map (fun k => decide ((β k).val % 2 = 0)) =
      List.ofFn (fun k => (s.legs v k).1.2) := by
  intro A β
  rw [relabelledFamily_words _ s.pick (routeBSelectedPlaneFamily_words s), List.map_ofFn]
  congr 1
  funext k
  let pick := relabelPick s.pick b w (Equiv.refl (Fin 0))
  change decide ((β (slotEnum s.q 0 (pick.symm ⟨v,k⟩))).val % 2 = 0) = _
  have h := pick.apply_symm_apply ⟨v,k⟩
  rcases hc : pick.symm ⟨v,k⟩ with i | i | i
  · rw [hc] at h
    have hPick : s.pick (.inl (b i)) = ⟨v,k⟩ := (relabelPick_inl _ _ _ _ _).symm.trans h
    have hColour := congrArg (fun l : Σ v, Fin (s.fields v) => (s.legs l.1 l.2).1.2) hPick
    rw [← hColour, s.black (b i)]
    simp only [β, routedSlotLabels, slotEnum_inl, Fin.append_left]
    simp [jetBlackLabel]
  · rw [hc] at h
    have hPick : s.pick (.inr (.inl (w i))) = ⟨v,k⟩ :=
      (relabelPick_inr_inl _ _ _ _ _).symm.trans h
    have hColour := congrArg (fun l : Σ v, Fin (s.fields v) => (s.legs l.1 l.2).1.2) hPick
    rw [← hColour, s.white (w i)]
    simp only [β, routedSlotLabels, slotEnum_inr_inl, Fin.append_left, Fin.append_right]
    simp [jetWhiteLabel]
  · exact i.elim0

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
