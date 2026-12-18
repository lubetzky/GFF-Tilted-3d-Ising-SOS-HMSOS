-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedHistory

/-! # Emitted degree of a transported signed history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The transmitted external block has the same cardinality on the
same history map used for the signed comparison. -/
theorem torusFirstStepBBFHistorySlotsTransported.externalCount
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    {a : GaussianOccurrenceFamily V N} {a' : GaussianOccurrenceFamily V M}
    {colour : Fin N → Bool} {colour' : Fin M → Bool} {F : Fin N ≃ Fin M}
    {move : TorusFirstStepBBFHistoryIndex a colour → TorusFirstStepBBFHistoryIndex a' colour'}
    (h : torusFirstStepBBFHistorySlotsTransported F move)
    (i : TorusFirstStepBBFHistoryIndex a colour) :
    firstTreeRoleCount (firstTreeChoiceRole colour i.1.val) .external =
      firstTreeRoleCount (firstTreeChoiceRole colour' (move i).1.val) .external := by
  obtain ⟨_, _, A, _⟩ := h i
  simpa only [Fintype.card_fin] using Fintype.card_congr A

end TiltedIsing.Impl.RG.Packet3
