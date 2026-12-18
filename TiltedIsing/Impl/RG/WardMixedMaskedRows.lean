-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootTupleReadout
public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import Mathlib.Tactic

/-! # Multilinear reconstruction with independent incoming Ward rows -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The projected native cumulant sums the coordinate representations
of each of its incoming slots independently. In particular the first
two slots may carry distinct fixed source words. -/
theorem wardMaskedCumulant_hasSum_of_slotRows
    {r : ℕ} {I : Fin r → Type}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Rows : ∀ i, I i → Field D L) (X : Fin r → Field D L)
    (read : Field D L →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    (∀ Y, read (Q Y) = read Y) →
    (∀ i u, Summable (fun k => ‖b.coord u (Q (Rows i k))‖)) →
    (∀ i u, HasSum (fun k => b.coord u (Q (Rows i k))) (b.coord u (Q (X i)))) →
    HasSum (fun p : ∀ i, I i => read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (Rows i (p i)))))))
      (read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i)))))) := by
  intro c Q b C hRead hs hRows
  let F := centeredCumulantTest C (n := r) read
  have hSub (Y : Field D L) : Q (substitute Y) = substitute (Q Y) :=
    torus_substitute_of_mode (fun k => if k ∈ lowShellModes c L j then 1 else 0) Y
  have hMask (Y : Fin r → Field D L) : F (Q ∘ Y) = F Y := by
    have h := nativeReceivingCumulant_projected_eq_of_mask D g L j
      (fun i => substitute (Q (Y i))) (fun i => substitute (Y i)) (fun i => by
        rw [hSub, hSub, receivingMask_idempotent])
    have h' := congrArg read h
    change read (Q (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (Q (Y i))))))) =
      read (Q (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (Y i)))))) at h'
    rw [hRead, hRead] at h'
    simpa only [F, centeredCumulantTest_apply, Function.comp_apply] using h'
  have h := hasSum_basis_multilinear_of_slotCoordinates b F (fun i k => Q (Rows i k)) (Q ∘ X) hs hRows
  rw [hMask X] at h
  have h' : HasSum (fun p : ∀ i, I i => F (fun i => Rows i (p i))) (F X) :=
    h.congr_fun fun p => (hMask (fun i => Rows i (p i))).symm
  simpa only [F, centeredCumulantTest_apply] using h'

end TiltedIsing.Impl.RG.Weak51.WardMerger
