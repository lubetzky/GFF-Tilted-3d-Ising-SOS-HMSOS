-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityShiftPreimages

/-!
# The preimage equivalence for a common diagonal shift

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: undoing the common translation is the inverse map,
so the constrained one-step counts agree at every excess.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

@[simp] theorem diagonalShiftSpin_inverse (k : ℤ) (σ : Cube → Bool) :
    diagonalShiftSpin (-k) (diagonalShiftSpin k σ) = σ := by
  funext c
  simp [diagonalShiftSpin, Prod.add_def]

@[simp] theorem diagonalShiftSupport_inverse (k : ℤ) (D : Finset Square) :
    diagonalShiftSupport (-k) (diagonalShiftSupport k D) = D := by
  ext x
  simp [Prod.add_def]

@[simp] theorem diagonalShiftHeight_inverse (k : ℤ) (h : Square → ℤ) :
    diagonalShiftHeight (-k) (diagonalShiftHeight k h) = h := by
  funext x
  simp [diagonalShiftHeight, Prod.add_def]

/-- Translation is an equivalence of the actual constrained preimage
sets, preserving excess exactly (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def hmsosPreimageShiftEquiv (k : ℤ) (h : Square → ℤ) (D : Finset Square) (E : ℕ) :
    HMSOSOneStepPreimages h D E ≃
      HMSOSOneStepPreimages (diagonalShiftHeight k h) (diagonalShiftSupport k D) E where
  toFun σ := ⟨diagonalShiftSpin k σ.val, diagonalShiftSpin_mem k h D E σ.val σ.property⟩
  invFun τ := ⟨diagonalShiftSpin (-k) τ.val, by
    simpa only [diagonalShiftHeight_inverse, diagonalShiftSupport_inverse] using
      diagonalShiftSpin_mem (-k) _ _ E τ.val τ.property⟩
  left_inv σ := Subtype.ext (diagonalShiftSpin_inverse k σ.val)
  right_inv τ := Subtype.ext (by
    simpa only [neg_neg] using diagonalShiftSpin_inverse (-k) τ.val)

/-- The count at each excess is invariant under the common diagonal
ambiguity of the lift (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem hmsosPreimageCount_shift (k : ℤ) (h : Square → ℤ) (D : Finset Square) (E : ℕ) :
    (HMSOSOneStepPreimages h D E).ncard =
      (HMSOSOneStepPreimages (diagonalShiftHeight k h) (diagonalShiftSupport k D) E).ncard :=
  Nat.card_congr (hmsosPreimageShiftEquiv k h D E)

end
end TiltedIsing.Impl.Lozenge
