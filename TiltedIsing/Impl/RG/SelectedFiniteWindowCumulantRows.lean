-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCumulantMask
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import Mathlib.Tactic

/-! # Signed multilinear readout of a finite-window shell order -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

/-- Each vertex can use its own signed receiving family. The fixed-order
readout sums over their product with the window's actual covariance.
This applies to both allocations of the two marked source slots. -/
theorem packet8_finiteWindowCumulant_hasSum_of_maskedRows
    {k : ℕ} {I : Fin k → Type} (w : Window) (g : ℝ) (j : ℕ) :
    let c := packet7InitialRadius w.D
    let b := basis (irDim c w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    ∀ (Y : ∀ i, I i → Alg (irDim c w.L)) (X : Fin k → Alg (irDim c w.L)),
      (∀ i u, Summable (fun a => ‖b.coord u (Q (Y i a))‖)) →
      (∀ i u, HasSum (fun a => b.coord u (Q (Y i a))) (b.coord u (Q (X i)))) →
      ∀ read : Alg (irDim c w.L) →ₗ[ℂ] ℂ, (∀ A, read (Q A) = read A) →
        HasSum (fun p : ∀ i, I i => read (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal C) (fun i => splitAlg (substitute (Y i (p i)))))))
          (read (phiEmbed (gaussianCovarianceJointCumulant
            (Matrix.diagonal C) (fun i => splitAlg (substitute (X i)))))) := by
  intro c b Q C Y X hs hx read hr
  let F := centeredCumulantTest (Matrix.diagonal C) (n := k) read
  have hId (A : Alg (irDim c w.L)) : Q (Q A) = Q A := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro i
    split_ifs <;> norm_num
  have hSub (A : Alg (irDim c w.L)) : Q (substitute A) = substitute (Q A) :=
    torus_substitute_of_mode (fun l => if l ∈ lowShellModes c w.L j then 1 else 0) A
  have hF (A : Fin k → Alg (irDim c w.L)) : F (Q ∘ A) = F A := by
    have hc := packet8_finiteWindowCumulant_projected_eq_of_mask w g j
      (fun i => substitute (Q (A i))) (fun i => substitute (A i))
      (fun i => by rw [hSub, hSub, hId])
    have hread := congrArg read hc
    change read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (Q (A i))))))) =
      read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (A i)))))) at hread
    rw [hr, hr] at hread
    simpa only [F, centeredCumulantTest_apply, Function.comp_apply] using hread
  have hsum := hasSum_basis_multilinear_of_slotCoordinates b F
    (fun i a => Q (Y i a)) (Q ∘ X) hs hx
  rw [hF X] at hsum
  have hRows (p : ∀ i, I i) : F (fun i => Q (Y i (p i))) = F (fun i => Y i (p i)) :=
    hF _
  simp only [hRows, F, centeredCumulantTest_apply] at hsum
  exact hsum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
