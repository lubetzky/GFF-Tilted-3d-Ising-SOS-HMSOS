-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointActivity
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointDegree
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointSites
public import TiltedIsing.External.Defs.GMT17PrintedBareFieldAt
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- One phased bare contour monomial of (2.43)–(2.44), p. 18.
The color sum in each occurrence is linear, so a contracted occurrence
enters a single bilinear covariance. -/
noncomputable def BareEndpoint.words (a : ℝ) (e : BareEndpoint) (x : Position) :
    TreeWords :=
  [⟨e.degree, ⟨e.activity a, fun i => bareFieldAt (x + e.sites i)⟩⟩]

end TiltedIsing.Impl.Reference.GMT17Printed
