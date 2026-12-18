-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateFootprint
public import TiltedIsing.Impl.Interface.FirstFiberBudget

/-! # Translation of oriented plaquette orbits -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris
noncomputable section

/-- Translation of physical quotient faces, preserving their direction and side label. -/
def quotientOrientedFaceShift (Q : FiniteTransverseQuotient) (u : Cube) :
    QuotientOrientedFace Q ≃ QuotientOrientedFace Q where
  toFun q := ((q.1.1 + QuotientAddGroup.mk u, q.1.2), q.2)
  invFun q := ((q.1.1 - QuotientAddGroup.mk u, q.1.2), q.2)
  left_inv q := by obtain ⟨⟨c, j⟩, o⟩ := q; simp
  right_inv q := by obtain ⟨⟨c, j⟩, o⟩ := q; simp

/-- Projection to physical face orbits commutes with arbitrary cube translations. -/
theorem quotientOrientedFace_shift (Q : FiniteTransverseQuotient) (u : Cube)
    (q : OrientedReferenceFace) :
    quotientOrientedFace Q (orientedFaceShift u q) =
      quotientOrientedFaceShift Q u (quotientOrientedFace Q q) := by
  obtain ⟨⟨c, j⟩, o⟩ := q
  simp [quotientOrientedFace, orientedFaceShift, quotientOrientedFaceShift,
    QuotientAddGroup.mk_add]

end
end TiltedIsing.Impl.Interface
