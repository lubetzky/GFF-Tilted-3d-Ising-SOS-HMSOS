-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import all TiltedIsing.Impl.RG.DressedReferenceParity
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.ReceivingParity
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import all TiltedIsing.Impl.Reference.ReceivingContractions

/-! # Prepared coordinates of the auxiliary ordinary recursion -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The prepared auxiliary successor reads the signed logarithmic orders in
outgoing field units, with the outgoing kinetic jet subtracted once at the
first order index. The coordinate can be any one supported by the next
receiving mask. -/
theorem finiteWindowOrdinary_preparedCoord_hasSum_of_vacuumLog
    (w : Window) (g B : ℝ) (j : ℕ) (hScalar : scalarPart (ordinary w g j B) = 0)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c B j z
    let X := substitute (gmt20NativeShellInput P c B z (ordinary w g j B))
    let Q := nativeReceivingLowModeProjection c B (j+1)
    let read := (basis (irDim c B)).coord u
    let K := localQuadratic c B (fun _ => 0) (fun ω =>
      (z' * Complex.I * P.sqrtDisc, -z' * ((ω : ℤ) : ℂ) * P.sqrtDisc))
    (∀ V, read (Q V) = read V) →
    Summable (fun r => ‖scalarPart (stepLogCoefficient C X r)‖) →
    scalarPart (ordinary w g (j+1) B) = 0 ∧
      HasSum (fun r => (1+z')⁻¹ ^ (u.card/2) *
        (read (Q (stepLogCoefficient C X (r+1))) - if r = 0 then read (Q K) else 0))
        (read (Q (gmt20NativeShellInput P c B z' (ordinary w g (j+1) B)))) := by
  intro c P z z' C X Q read K hMask hVac
  have hX : scalarPart X = 0 := by
    change scalarPart (substitute (gmt20NativeShellInput P c B z (ordinary w g j B))) = 0
    rw [scalarPart_substitute]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero P c B z _ hScalar
  have hEven : parityMap _ (splitAlg X) = splitAlg X := by
    have hV := packet9ReferenceSubstitute_even
      (packet9ReferenceShellInput_even w.D B z (finiteWindowOrdinary_even w g B j))
    change parityMap _ X = X at hV
    unfold splitAlg
    rw [Packet7R1.parityMap_exteriorMap, hV]
  obtain ⟨hW, hlog⟩ := stepLog_coord_hasSum_of_vacuumLog C hX hEven hVac
  have hV : ordinary w g (j+1) B = logNormalized (partialWick C (expTrunc X)) := rfl
  refine ⟨hV ▸ scalarPart_logNormalized hW, ?_⟩
  have hOrders : HasSum (fun r => read (stepLogCoefficient C X (r+1)))
      (read (ordinary w g (j+1) B)) := by
    rw [hV]
    exact hlog u hu
  have hK : HasSum (fun r : ℕ => if r = 0 then read K else 0) (read K) :=
    hasSum_ite_eq 0 _
  simp only [hMask]
  rw [gmt20NativeShellInput, coord_rescaleEven, map_sub]
  exact (hOrders.sub hK).mul_left ((1+z')⁻¹ ^ (u.card/2))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
