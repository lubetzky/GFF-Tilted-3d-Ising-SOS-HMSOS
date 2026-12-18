-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCurvatureShells
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement

/-! # Scale ceiling for the Route B curvature comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3

/-- The compact native curvature estimate supplies this common scale ceiling
before the stopped member is selected. -/
@[expose] noncomputable def packet8RouteBCurvatureScaleCap (support : P188.Pos) : P188.Pos :=
  let h := routeB_curvatureShells_on_compactNativeCharts support.val support.property
  let hScale := h.choose_spec
  let hκ := hScale.choose_spec
  let hLine := hκ.choose_spec
  let hGram := hLine.choose_spec
  let hCurvature := hGram.choose_spec
  ⟨hScale.choose, hCurvature.choose_spec.2.1⟩

end TiltedIsing.Impl.RG.Weak51
