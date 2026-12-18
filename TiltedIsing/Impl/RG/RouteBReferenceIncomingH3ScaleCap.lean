-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceIncomingReceiverRows
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarFourier

/-! # Common scale cap for H₃ on the selected incoming receiver -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.GMT17Printed
open PlaneContract

/-- Preselection cap for the absolute rows on the incoming provider's
receiver and the lattice displacement mass of the scalar Fourier sum. -/
@[expose] noncomputable def packet8RouteBReferenceIncomingH3ScaleCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input)
    (hIncoming : Packet9RouteBSelectedLocalizedIncoming support.val) : P188.Pos :=
  let receiver := routeB_selectedReceiverAbsoluteRows_of_localizedIncoming
    support.val support.property hPrinted hIncoming
  let mass := routeB_selectedItem5Plane_hasSum_BBFRows_of_proposition10
    support.val support.property hPrinted
  ⟨min receiver.choose mass.choose, lt_min receiver.choose_spec.1 mass.choose_spec.1⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
