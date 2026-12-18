-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # Ordinary connected orders from the guarded receiving-mask reconstruction -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

/-- The guarded ordinary input reconstruction determines each signed
connected shell order on the same labelled vertex tuples. The readout
can be the scalar coordinate, since it too is invariant under the
receiving projection. -/
theorem nativeOrdinaryOrder_hasSum_of_maskedRows
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j n : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    ∀ Y : I → Alg (irDim c L),
      (∀ u, Summable (fun i => ‖b.coord u (Q (Y i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Y i))) (b.coord u (Q A))) →
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X, read (Q X) = read X) →
        HasSum (fun p : Fin n → I => (n.factorial : ℂ)⁻¹ *
          read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (Y (p i)))))))
          (read (stepLogCoefficient C (substitute A) n)) := by
  intro c P V A Q C b Y hYs hY read hRead
  classical
  let F := centeredCumulantTest (Matrix.diagonal C) (n := n) read
  have hSub (X : Alg (irDim c L)) : Q (substitute X) = substitute (Q X) :=
    torus_substitute_of_mode (fun k => if k ∈ lowShellModes c L j then 1 else 0) X
  have hId (X : Alg (irDim c L)) : Q (Q X) = Q X := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro i
    split_ifs <;> norm_num
  have hF (X : Fin n → Alg (irDim c L)) : F (Q ∘ X) = F X := by
    have hc := nativeReceivingCumulant_projected_eq_of_mask D g L j
      (fun i => substitute (Q (X i))) (fun i => substitute (X i))
      (fun i => by rw [hSub, hSub, hId])
    have hc' := congrArg read hc
    change read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (Q (X i))))))) =
      read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (X i)))))) at hc'
    rw [hRead, hRead] at hc'
    simpa only [F, centeredCumulantTest_apply, Function.comp_apply] using hc'
  have hsum : HasSum (fun p : Fin n → I => F (fun i => Q (Y (p i)))) (F (fun _ => Q A)) :=
    hasSum_basis_multilinear_of_slotCoordinates b F (fun _ i => Q (Y i)) (fun _ => Q A)
      (fun _ => hYs) (fun _ => hY)
  change HasSum (fun p : Fin n → I => F (Q ∘ (Y ∘ p))) (F (Q ∘ fun _ => A)) at hsum
  simp only [hF] at hsum
  simp only [stepLogCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  simpa only [F, centeredCumulantTest_apply, Function.comp_apply] using
    hsum.mul_left ((n.factorial : ℂ)⁻¹)

/-- An all-order majorant for the scalar signed tuples supplies the vacuum
logarithm summability required by the successor assembly. The tuple
series are taken on the same incoming labels as the positive degrees. -/
theorem nativeOrdinaryVacuumLog_summable_of_maskedRows_and_majorant
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    ∀ (Y : I → Alg (irDim c L)),
      (∀ u, Summable (fun i => ‖b.coord u (Q (Y i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Y i))) (b.coord u (Q A))) →
      ∀ M : ℝ≥0∞, M < ⊤ →
        (∀ n : ℕ, (∑' p : Fin (n+1) → I, ‖((n+1).factorial : ℂ)⁻¹ *
          scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (Y (p i))))))‖ₑ) ≤ M * (2 : ℝ≥0∞)⁻¹ ^ n) →
        Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute A) n)‖) := by
  intro c P V A Q C b Y hYs hY M hM hBound
  have hScalar (X : Alg (irDim c L)) : scalarPart (Q X) = scalarPart X := by
    simp only [Q, nativeReceivingLowModeProjection_eq, scalarPart, Module.Basis.coord_apply, repr_torus,
      Finset.prod_empty, one_mul]
  have hMajorant (n : ℕ) :
      ‖scalarPart (stepLogCoefficient C (substitute A) (n+1))‖ₑ ≤
        M * (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hSum := nativeOrdinaryOrder_hasSum_of_maskedRows D g L j (n+1) Y hYs hY scalarPart hScalar
    exact (hSum.enorm_le_of_bounded ENNReal.summable.hasSum (fun _ => le_rfl)).trans (hBound n)
  apply (summable_nat_add_iff 1).mp
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have h := ENNReal.tsum_le_tsum hMajorant
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two] at h
  exact (h.trans_lt (ENNReal.mul_lt_top hM (by norm_num))).ne

end TiltedIsing.Impl.Reference.Packet7R1
