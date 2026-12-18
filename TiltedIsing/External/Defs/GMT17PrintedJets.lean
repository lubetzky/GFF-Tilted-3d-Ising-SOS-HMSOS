-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17PrintedAction
public import TiltedIsing.External.Defs.GMT17PrintedFreeMomenta
public import TiltedIsing.External.Defs.GMT17PrintedHasConservingGerm
public import TiltedIsing.External.Defs.GMT17PrintedHorizontal
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Topology

/-- The quartic coefficient and relative kinetic slope of the printed action.
For colors (1,2,3,4) the ordered exterior coefficient includes the signed
sum in (6.33), p. 51. For colors (1,1) the ordered exterior coefficient
includes both assignments of the two generators. Antisymmetry adds the
two assignments, so dividing by two reads the kernel convention of (6.17),
p. 49. Its horizontal derivative is a₁ = iz by (6.21), p. 49 and (6.40),
p. 52. In the same convention b₁ = −z by (6.21) and (B.8), p. 85.
The kinetic condition differentiates along the horizontal conserving
line, as in the first coordinate partial of (6.17), p. 49. The p. 51
bullet gives the opposite sign for b₁ . -/
def Jets (j : ℕ) (V : Action j) (ell z : ℝ) : Prop :=
  ∃ (F : FreeMomenta 3 → ℂ) (G : FreeMomenta 1 → ℂ),
    HasConservingGerm (V 1) id F ∧
    HasConservingGerm (V 0) (fun _ => 0) G ∧
    F 0 = (ell : ℂ) ∧
    HasDerivAt (fun t => (2 : ℂ)⁻¹ * G (horizontal t)) (Complex.I * (z : ℂ)) 0

end TiltedIsing.Impl.Reference.GMT17Printed
