-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.RootedPolymerConvergence
import TiltedIsing.Impl.Ising.ClusterExpansionAlternatingSign
import TiltedIsing.Impl.Ising.ClusterExpansionCountable
import TiltedIsing.Impl.Ising.ClusterExpansionFiniteKP
import TiltedIsing.Impl.Ising.ClusterExpansionMarkedConvolution

/-! # Rooted polymer cluster expansion -/

public section

namespace TiltedIsing.Impl.ClusterExpansion

/-- Kotecký–Preiss convergence in the form of Friedli–Velenik, Chapter 5,
Proposition 5.3, Theorem 5.4, and Remark 5.5. This proves the sealed
`ext.RootedPolymerConvergenceInput.v1` statement. -/
theorem rootedPolymerConvergenceInput : RGExternalDraft.RootedPolymerConvergenceInput :=
  rootedPolymerConvergenceInput_of_finitePackets ursellAlternatingSign
    markedComponentConvolution finiteKoteckyPreiss_of_sign_and_marked

end TiltedIsing.Impl.ClusterExpansion

end
