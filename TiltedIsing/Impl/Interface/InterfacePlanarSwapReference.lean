-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarHistory
public import TiltedIsing.Impl.Sos.PlanarHistoryFamilyEquiv

/-! # Reference agreement for the vertical swap

The common vertical footprint fixes the old and rebased lower histories
on every fiber in its neighborhood (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

/-- The final state of the lower history and its rebase agree wherever the
original references agree. -/
theorem interfacePlanarSwap_lowerFinal_eq_of_reference_eq
    {φ ψ : PlanarFootprintReference} (H : SosFinitePlanarHistory φ) (c : Cube)
    (hc : φ.spin c = ψ.spin c) : H.finalState.1 c = H.rebaseFinal ψ c := by
  have hi : H.rebaseIntermediate ψ c = H.intermediate.1 c :=
    planarHistory_rebaseSpin_eq_of_reference_eq 0 H.intermediate.1 φ.spin ψ.spin c hc
  exact (planarHistory_rebaseSpin_eq_of_reference_eq 1 H.finalState.1 H.intermediate.1
    (H.rebaseIntermediate ψ) c hi.symm).symm

/-- A common vertical footprint fixes the lower-stage reference throughout
the entire neighborhood of each vertical defect. -/
theorem interfacePlanarSwap_vertical_reference_eq_of_commonFootprint
    {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (d : ↥H.vertical)
    (hP : H.assignedFootprint (.inr d) ⊆ orientedReferenceFaces ψ.spin) :
    ∀ c, axisPlanePoint 2 c ∈ nbhd2 (axisDefectSupport 2 d.1.1.1 H.lower.finalState.1) →
      H.lower.finalState.1 c = H.lower.rebaseFinal ψ c := by
  intro c hc
  apply interfacePlanarSwap_lowerFinal_eq_of_reference_eq H.lower c
  exact planarHistory_referenceEq_of_commonFootprint 2 φ.spin ψ.spin
    (planarHistory_reference_orders φ).2.2 (planarHistory_reference_orders ψ).2.2
    (φ.ends 2) (ψ.ends 2) _ hP c hc

end TiltedIsing.Impl.Interface
