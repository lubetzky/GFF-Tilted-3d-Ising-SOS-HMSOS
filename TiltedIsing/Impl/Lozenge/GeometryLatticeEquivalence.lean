-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticePreimages

/-!
# The preimage equivalence for a lattice translation

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: undoing the common translation is the inverse map,
so the constrained one-step counts agree at every excess.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

@[simp] theorem latticeShiftSpin_inverse (v : Cube) (σ : Cube → Bool) :
    latticeShiftSpin (-v) (latticeShiftSpin v σ) = σ := by
  funext c
  simp [latticeShiftSpin, Prod.add_def]

@[simp] theorem latticeShiftSupport_inverse (v : Cube) (D : Finset Square) :
    latticeShiftSupport (-v) (latticeShiftSupport v D) = D := by
  ext x
  simp [Prod.add_def]

@[simp] theorem latticeShiftHeight_inverse (v : Cube) (h : Square → ℤ) :
    latticeShiftHeight (-v) (latticeShiftHeight v h) = h := by
  funext x
  simp [latticeShiftHeight, Prod.add_def]

/-- Translation is an equivalence of the actual constrained preimage
sets, preserving excess exactly (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def hmsosPreimageLatticeEquiv (v : Cube) (h : Square → ℤ) (D : Finset Square) (E : ℕ) :
    HMSOSOneStepPreimages h D E ≃
      HMSOSOneStepPreimages (latticeShiftHeight v h) (latticeShiftSupport v D) E where
  toFun σ := ⟨latticeShiftSpin v σ.val, latticeShiftSpin_mem v h D E σ.val σ.property⟩
  invFun τ := ⟨latticeShiftSpin (-v) τ.val, by
    simpa only [latticeShiftHeight_inverse, latticeShiftSupport_inverse] using
      latticeShiftSpin_mem (-v) _ _ E τ.val τ.property⟩
  left_inv σ := Subtype.ext (latticeShiftSpin_inverse v σ.val)
  right_inv τ := Subtype.ext (by
    simpa only [neg_neg] using latticeShiftSpin_inverse (-v) τ.val)

/-- The count at each excess is invariant under the common diagonal
ambiguity of the lift (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem hmsosPreimageCount_latticeShift (v : Cube) (h : Square → ℤ) (D : Finset Square) (E : ℕ) :
    (HMSOSOneStepPreimages h D E).ncard =
      (HMSOSOneStepPreimages (latticeShiftHeight v h) (latticeShiftSupport v D) E).ncard :=
  Nat.card_congr (hmsosPreimageLatticeEquiv v h D E)

end
end TiltedIsing.Impl.Lozenge
