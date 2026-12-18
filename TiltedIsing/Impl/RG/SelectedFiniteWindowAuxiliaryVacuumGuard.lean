-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity

/-! # Propagation of the scalar guard on the auxiliary history -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann Filter

/-- Absolute scalar-log summability on the actual auxiliary ordinary
input makes the outgoing vacuum nonzero and propagates scalar-freeness
through its normalized logarithm. -/
theorem finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog
    (w : Window) (g B : ℝ) (j : ℕ) (hScalar : scalarPart (ordinary w g j B) = 0) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c B j z
    let X := substitute (gmt20NativeShellInput P c B z (ordinary w g j B))
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
      scalarPart (step w B j z (ordinary w g j B)) ≠ 0 ∧
      scalarPart (ordinary w g (j+1) B) = 0 := by
  intro c P z C X hLog
  have hX : scalarPart X = 0 := by
    dsimp only [X]
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c B z _ hScalar
  have hEven : parityMap _ (splitAlg X) = splitAlg X := by
    have hV := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D B z (finiteWindowOrdinary_even w g B j))
    change parityMap _ X = X at hV
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, hV]
  obtain ⟨hW,_⟩ := stepLog_coord_hasSum_of_vacuumLog C hX hEven hLog
  exact ⟨hW, scalarPart_logNormalized hW⟩

/-- A scalar-log bound conditional on the incoming scalar guard suffices
on each eventual auxiliary-period tail. The depth-zero condition is
supplied by the lifted seed. -/
theorem finiteWindowAuxiliaryVacuum_eventually_ne_zero_of_vacuumLogs
    (w : Window) (g : ℝ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g
    (∀ j, ∀ᶠ B : ℝ in atTop,
      scalarPart (ordinary w g j B) = 0 → Summable (fun n => ‖scalarPart
        (stepLogCoefficient (P.shellCovariance c B j (z j)) (substitute
          (gmt20NativeShellInput P c B (z j) (ordinary w g j B))) n)‖)) →
    ∀ j, ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0 ∧
      scalarPart (step w B j (z j) (ordinary w g j B)) ≠ 0 := by
  intro c P z hLog
  have hScalar (j : ℕ) : ∀ᶠ B in atTop, scalarPart (ordinary w g j B) = 0 := by
    induction j with
    | zero => exact Eventually.of_forall (finiteWindowOrdinary_zero_scalarPart w g)
    | succ j ih =>
      filter_upwards [ih, hLog j] with B hB hs
      exact (finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g B j hB (hs hB)).2
  intro j
  filter_upwards [hScalar j, hLog j] with B hB hs
  exact ⟨hB, (finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g B j hB (hs hB)).1⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
