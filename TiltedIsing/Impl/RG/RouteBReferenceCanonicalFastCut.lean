-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarCutReadout
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum

/-! # The Item 5 fast-slot enumeration of a selected vacuum occurrence -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The Item 5 datum, with its dimensions identified block by block,
is obtained by permuting the two fast blocks of the selected plane
occurrence. Its incoming vertex words are still in their original order. -/
theorem packet9RouteB_vacuumDatum_eq_relabelled_fast_cut
    {m : ℕ} (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let V := packet9RouteBVacuumDatum d
    let q := vacuumPairs V
    let t := firstTreeRoleCount (jetKernelOneStepInputRole V.selection
      (fun i k => jetKernelOneStepColorRepresentative (V.color i k))) .external
    let c := finCongr (packet9RouteBVacuumDatum_pairs d).symm
    let z : Fin 0 ≃ Fin t := finCongr V.vacuum.symm
    let C := (slotEnum d.q 0).symm.trans
      ((c.sumCongr (c.sumCongr z)).trans (slotEnum q t))
    ∃ b w : Equiv.Perm (Fin d.q),
      relabelledFamily (selectedPlaneOccurrenceFamily d) b w (Equiv.refl _) =
        firstTreeOccurrenceRelabel V.family C := by
  intro V q t c z C
  obtain ⟨b,w,e,hA,hb,hw,_⟩ := packet9RouteBVacuumDatum_cutSigns d
  let b₀ := b.trans c.symm
  let w₀ := w.trans c.symm
  have he : e = (slotPerm b₀ w₀ (Equiv.refl (Fin 0))).trans C := by
    ext i
    obtain ⟨x,rfl⟩ := (slotEnum d.q 0).surjective i
    rw [Equiv.trans_apply, slotPerm_slotEnum]
    rcases x with x | x | x
    · rw [hb, blockPerm_inl]
      simp [C,b₀]
    · rw [hw, blockPerm_inr_inl]
      simp [C,w₀] <;> rfl
    · exact x.elim0
  refine ⟨b₀.symm,w₀.symm,?_⟩
  have hs : slotPerm b₀.symm w₀.symm (Equiv.refl (Fin 0)) =
      (slotPerm b₀ w₀ (Equiv.refl (Fin 0))).symm := by
    apply Equiv.ext
    intro i
    apply (slotPerm b₀ w₀ (Equiv.refl (Fin 0))).injective
    obtain ⟨x,rfl⟩ := (slotEnum d.q 0).surjective i
    rw [Equiv.apply_symm_apply, slotPerm_slotEnum, slotPerm_slotEnum]
    rcases x with x | x | x
    · simp
    · simp
    · exact x.elim0
  unfold relabelledFamily
  rw [hs, hA, he]
  apply occurrenceFamily_eq_of_words_owner
  · funext i
    simp [firstTreeOccurrenceRelabel, List.map_map, Function.comp_def] <;> rfl
  · funext i
    simp [firstTreeOccurrenceRelabel] <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
