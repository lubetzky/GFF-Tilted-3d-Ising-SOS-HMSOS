-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalFastCut
import TiltedIsing.Impl.RG.RouteBReferenceFastCutSigma
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumDatum

/-! # Transport of the Item 5 vacuum cut -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1
open Packet3

/-- The vacuum occurrence agrees with the plane cut after permuting its two fast blocks. -/
theorem vacuumFastCutSigma {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    let V := packet9RouteBVacuumDatum d
    let t := firstTreeRoleCount (jetKernelOneStepInputRole V.selection
      (fun i k => jetKernelOneStepColorRepresentative (V.color i k))) .external
    ∃ b w : Equiv.Perm (Fin d.q),
      (⟨d.q, 0, relabelledFamily (selectedPlaneOccurrenceFamily d) b w (Equiv.refl _)⟩ :
        Σ q t : ℕ, GaussianOccurrenceFamily (Fin (d.r+1)) (q+q+t)) =
        ⟨vacuumPairs V, t, V.family⟩ := by
  intro V t
  obtain ⟨b,w,h⟩ := packet9RouteB_vacuumDatum_eq_relabelled_fast_cut d
  refine ⟨b,w,?_⟩
  rw [h]
  exact fastCutSigma_of_counts (packet9RouteBVacuumDatum_pairs d) V.vacuum V.family

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
