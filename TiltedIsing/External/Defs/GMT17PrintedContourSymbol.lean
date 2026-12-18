-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TiltedIsing.External.Defs.GMT17NativeFermiPhase
public import TiltedIsing.External.Defs.GMT17NativeFermiPrefactor
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17NativePositionCharacter
public import TiltedIsing.External.Defs.GMT17PrintedMomentum

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The ordered exterior coefficient of a single phased contour from
(2.22), (2.43)–(2.44), pp. 15 and 18, with the momenta from (6.5),
pp. 46–47. Rows are contour slots and columns are test generators.
The determinant includes every assignment with its exterior sign. -/
noncomputable def contourSymbol {n : ℕ} (sites : Fin n → Position) (color : Fin n → Fin 4)
    (k : Fin n → Momentum) : ℂ :=
  (Matrix.of fun i t =>
    fermiPrefactor (color t) * fermiPhase (color t) (sites i) *
      positionCharacter (-k t) (sites i)).det

end TiltedIsing.Impl.Reference.GMT17Printed
