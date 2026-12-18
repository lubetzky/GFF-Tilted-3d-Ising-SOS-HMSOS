-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpoint
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointActivity
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointSites
public import TiltedIsing.External.Defs.GMT17PrintedContourSymbol
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Positive-degree bare coefficients of (2.43)–(2.44), (2.48), (2.52),
pp. 18–20, and (6.50), p. 54. The length-two contour occurs twice and
has weight 2α. Each longer proper contour has weight α^(m−1) and
the ordered bond factors (−1)^m b^m from (2.50). -/
noncomputable def bareSymbol (a : ℝ) : (d : ℕ) →
    (Fin (2 * (d + 1)) → Fin 4) → (Fin (2 * (d + 1)) → Momentum) → ℂ
  | 0, _, _ => 0
  | 1, c, k => BareEndpoint.plaquette.activity a * contourSymbol BareEndpoint.plaquette.sites c k
  | d + 2, c, k =>
    ∑ b : Bool, (BareEndpoint.contour b d).activity a *
      contourSymbol (BareEndpoint.contour b d).sites c k

end TiltedIsing.Impl.Reference.GMT17Printed
