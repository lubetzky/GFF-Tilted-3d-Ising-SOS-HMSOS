-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.PositionContactCoefficients

/-! # The ordinary native contact has zero Taylor remainder -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverLeaf_dirac_mul {f : ℕ} (D : AdaptedInfraredCutoffData)
    (d : Fin f → List (Fin 2)) (a : ℂ) (p : Slots f 0 → Plane) :
    receiverLeaf D (VectorMeasure.dirac 0 a) d p =
      (∏ i : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl i)) (d i)) * a := by
  simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, VectorMeasure.integral_dirac,
    planeLeafPhase, planeLinePairing_apply, ContinuousLinearMap.mul_apply']

/-- The local atoms in the outgoing ordinary native rows contribute
their entire symbol to the Taylor polynomial and zero to the remainder. -/
theorem packet9RouteB_receiverLocal_nativeAtom
    (D : AdaptedInfraredCutoffData) (l : NativePositionLocalLabel 0) (a : ℂ)
    (p : Slots (nativePositionLocalWordLabels.degree 0 l) 0 → Plane) :
    let d := nativePositionLocalWordLabels.directions 0 l
    receiverLocal D d (VectorMeasure.dirac 0 a) p =
      receiverLeaf D (VectorMeasure.dirac 0 a) d p := by
  intro d
  rw [receiverLeaf_dirac_mul]
  rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
  · change receiverLocal D (fun _ : Fin 2 => []) (VectorMeasure.dirac (0 : Pos 2 0) a) p =
      (∏ i : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl i)) []) * a
    simp [receiverLocal, planeTrimLocal, planeFirstMoment, ordinaryJetOrder, planeDerivFactor,
      planeLinePairing, VectorMeasure.integral_dirac]
  · let dirs := nativePositionQuadraticContactDirs (some (field,axis))
    change receiverLocal D dirs (VectorMeasure.dirac (0 : Pos 2 0) a) p =
      (∏ i : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl i)) (dirs i)) * a
    have h : ordinaryJetOrder dirs = 1 := by
      fin_cases field <;> simp [dirs, nativePositionQuadraticContactDirs, ordinaryJetOrder, Fin.sum_univ_two]
    simp [receiverLocal, planeTrimLocal, h]
    exact Or.inl rfl
  · change receiverLocal D (fun _ : Fin 4 => []) (VectorMeasure.dirac (0 : Pos 4 0) a) p =
      (∏ i : Fin 4, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl i)) []) * a
    simp [receiverLocal, planeTrimLocal, ordinaryJetOrder, planeDerivFactor]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
