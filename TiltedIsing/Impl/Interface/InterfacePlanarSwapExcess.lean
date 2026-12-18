-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapAssembly
import TiltedIsing.Impl.Sos.PlanarHistoryReferenceInvariants

/-! # Relative area under the planar reference swap

The three stage excesses combine to give the same complete relative area
over either reference (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

/-- The assembled three-stage reference swap preserves complete excess area. -/
theorem interfacePlanarSwap_history_excess
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P) :
    (interfacePlanarSwap_history H P hP hψP hD).excess = H.excess := by
  apply Int.cast_injective (α := ℝ)
  rw [InterfaceFinitePlanarHistory.excess_eq_stages,
    InterfaceFinitePlanarHistory.excess_eq_stages]
  change (H.lower.rebase ψ P hP hψP).excess +
    ((∑' b : Bond, sosLocalityBondWeight
      (planarHistory_rebaseSpin 2 H.interface.1 H.lower.finalState.1 (H.lower.rebaseFinal ψ))
      (H.lower.rebaseFinal ψ) b : ℤ) : ℝ) = _
  rw [(H.lower.rebase_excess ψ P hP hψP).2.2,
    interfacePlanarSwap_interface_excess H P hψP hD]

end TiltedIsing.Impl.Interface
