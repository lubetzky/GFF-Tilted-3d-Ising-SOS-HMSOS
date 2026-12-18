-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Frozen.Defs.IsingEnergy

/-!
# One-step excess on the periodic energy carrier

The source definition is §3.2 [`sec:sos`]. On the finite periodic
carrier, the plaquette area is represented by the frozen per-cell Ising energy. The comparison
uses the periodic clause of `prop:sorting`; no plane intermediate-ends assertion is needed.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The excess of one periodic Tetris move, with its nonnegativity certificate
(§3.2 [`sec:sos`]). The value is the energy difference in `ℕ`; the
subtype certificate records that sorting makes this difference exact, rather than truncated.
Here the area is `TiltedIsing.isingEnergy` on one finite tilted period cell. -/
noncomputable def stepExcess (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ℤ × ℤ × ℤ → Bool)
    (hI : I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (i : Fin 3) :
    {E : ℕ // E + TiltedIsing.isingEnergy n (tetris i I) =
      TiltedIsing.isingEnergy n I} :=
  ⟨TiltedIsing.isingEnergy n I - TiltedIsing.isingEnergy n (tetris i I),
    Nat.sub_add_cancel (isingEnergy_tetris_le n Θ₁ Θ₂ M I hI i)⟩

end TiltedIsing.Impl.Tetris

end
