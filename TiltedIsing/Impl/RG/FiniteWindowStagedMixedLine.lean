-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedPin
import all TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedHaarPin

/-! # Central line coordinates for the mixed Haar integral -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Write the Haar integral over the successor slots in the selected line
coordinates of the same history, keeping slot zero at its input positions. -/
theorem stagedMixedHaar_integral_eq_lineCoordinates_of_vertexImages
    {r q n : ℕ} {f : Fin (r + 1) → ℕ}
    (T : ℝ) [Fact (0 < T)]
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : (∀ i, Pos (f i) 0) → ℂ) (hF : Measurable F)
    (hImage : ∀ y (k : Fin (r + 1) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i)) = F y)
    (y : ∀ i, Pos (f i) 0) :
    let shift (z : Fin r → ReferenceUVSquareTorus T) : Fin (r + 1) → ℝ × ℝ :=
      Fin.cons 0 (fun i => referenceUV_squareCellLift T (z i))
    (∫ z, F (fun i l => y i l + shift z i)) =
      ∫ x, F (nativePositionHistoryPlacement A pick H 0 y x)
        ∂Measure.pi (fun _ : Fin H.1.val.toList.length =>
          (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) := by
  classical
  intro shift
  let I := {i : Fin (r + 1) // i ≠ 0}
  let e : Fin r ≃ I := finSuccAboveEquiv 0
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => ReferenceUVSquareTorus T) e
  let ν : Measure (ReferenceUVSquareTorus T) := volume
  have hE : MeasurePreserving E (Measure.pi fun _ : Fin r => ν) (Measure.pi fun _ : I => ν) :=
    measurePreserving_piCongrLeft (fun _ : I => ν) e
  have hLine := retainedHistory_pinned_eq_lineCoordinates T 0 A pick H F hF hImage y
  dsimp only at hLine
  rw [← hLine, ← hE.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  have hShift (i : Fin (r + 1)) : shift z i =
      referenceUV_squareCellLift T (if hi : i ≠ 0 then E z ⟨i, hi⟩ else 0) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [shift, referenceUV_squareCellLift_zero]
    · simp only [shift, Fin.cons_succ, dite_eq_left (Fin.succ_ne_zero j)]
      have he : e j = ⟨j.succ, Fin.succ_ne_zero j⟩ := by
        apply Subtype.ext
        exact Fin.succAbove_zero_apply j
      rw [← he]
      exact congrArg (referenceUV_squareCellLift T)
        (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ReferenceUVSquareTorus T) z j).symm
  exact congrArg F (funext fun i => funext fun l => congrArg (y i l + ·) (hShift i))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
