-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservationCode
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # A chart atom code retains all three stages -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- For localized atoms over a fixed reference, the finite change-set code
recovers the atom. Reconstruction uses the full spins and the two reverse
sorting identities, including any transition heights inside the chart. -/
theorem interfaceChartAtomCode_injOn_localized
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) :
    Set.InjOn (interfaceChartAtomCode (hφ := hφ) ch)
      {z | InterfaceHistoryLocalized z.history ch} := by
  intro z hz w hw hc
  have hlift : (interfacePlanarHistoryLift z.history ch hz).interface.1 =
      (interfacePlanarHistoryLift w.history ch hw).interface.1 := by
    funext c
    by_cases h : c ∈ ch.W
    · have hmem := Finset.ext_iff.mp hc c
      simp only [interfaceChartAtomCode, Finset.mem_filter, h, true_and] at hmem
      change interfaceLiftSpin φ.1 z.history.interface (ch.W : Set Cube) c =
        interfaceLiftSpin φ.1 w.history.interface (ch.W : Set Cube) c
      rw [interfaceLiftSpin_of_mem h, interfaceLiftSpin_of_mem h]
      generalize z.history.interface c = x at hmem ⊢
      generalize w.history.interface c = y at hmem ⊢
      generalize φ.1 c = p at hmem
      cases x <;> cases y <;> cases p <;> simp_all
    · change interfaceLiftSpin φ.1 z.history.interface (ch.W : Set Cube) c =
        interfaceLiftSpin φ.1 w.history.interface (ch.W : Set Cube) c
      rw [interfaceLiftSpin_of_notMem h, interfaceLiftSpin_of_notMem h]
  have hi := interfacePlanarHistoryLift_interface_injective z.history ch hz w.history hw hlift
  have hF : z.history.lower.finalSurface = w.history.lower.finalSurface :=
    z.history.verticalTetris.symm.trans ((congrArg (tetris 2) hi).trans w.history.verticalTetris)
  have hH : z.history.lower.intermediate = w.history.lower.intermediate :=
    z.history.lower.innerTetris.symm.trans ((congrArg (tetris 1) hF).trans w.history.lower.innerTetris)
  have hL := sosSmallLocality_history_eq_of_surfaces_eq z.history.lower w.history.lower hH hF
  have he : z.history = w.history := interfaceBudgetCompleteHistory_ext z.history w.history hL
    (sosSmallLocality_axisFamily_heq_of_patch_eq hF 2 z.history.verticalDefects w.history.verticalDefects
      z.history.verticalSeparated w.history.verticalSeparated z.history.verticalNonempty w.history.verticalNonempty
      (z.history.interfaceIsPatch.symm.trans (hi.trans w.history.interfaceIsPatch))) hi
  cases z with
  | mk X C hC =>
    cases w with
    | mk Y D hD =>
      dsimp only at he
      subst Y
      obtain ⟨d, hd⟩ := C.exists_rep
      have hCD : C = D := hd.symm.trans (hD d)
      subst D
      rfl

end
end TiltedIsing.Impl.Interface
