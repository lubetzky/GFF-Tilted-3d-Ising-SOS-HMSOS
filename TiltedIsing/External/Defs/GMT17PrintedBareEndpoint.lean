-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The bare monomial types at endpoint scale 1 in p. 58, item (2).
The length-two contour is the plaquette of (2.52), p. 20. Longer
contours in (2.43)–(2.44), p. 18, have the indicated orientation. -/
inductive BareEndpoint where
  | plaquette
  | contour (orientation : Bool) (lengthMinusThree : ℕ)

end TiltedIsing.Impl.Reference.GMT17Printed
