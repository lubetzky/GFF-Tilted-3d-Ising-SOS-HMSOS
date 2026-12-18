-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVJointReassembly
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog

/-! # Polarized homogeneous series of the retained UV logarithm -/

public section

open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The projected finite-cutoff homogeneous orders are the diagonal of
one explicitly polarized multilinear series. This identifies the
operator whose norm is used in the joint reassembly estimate. -/
theorem packet9UV_exists_projectedSeries
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) {m : ℕ}
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    let P := packet7C3Parameters D
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let Q := gmt20NativeRestrictModes b c L
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let X (z : ℂ × (Fin m → ℂ)) := substitute
      (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
        gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)
    ∃ p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ,
      (∀ n z, p n z = (n.factorial : ℂ)⁻¹ * (basis _).coord S
        (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (X (z i))))))) ∧
      ∀ n z, p n (fun _ => z) = (basis _).coord S (Q (stepLogCoefficient C (X z) n)) := by
  intro P b c Q C X
  let E := ℂ × (Fin m → ℂ)
  let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  let B (i : Fin m) := gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
  let Y : E →ₗ[ℂ] GaussianExternalAlgebra (irDim b L) (irDim b L) :=
    (splitAlg.toLinearMap.comp substitute.toLinearMap).comp
      (((LinearMap.fst ℂ ℂ (Fin m → ℂ)).smulRight A) +
        ∑ i, ((LinearMap.proj i).comp (LinearMap.snd ℂ ℂ (Fin m → ℂ))).smulRight (B i))
  have hY (z : E) : Y z = splitAlg (X z) := by
    have hV : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N = z.1 • A := by
      simp [A, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul, mul_assoc]
    simp only [Y, X, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply,
      AlgHom.toLinearMap_apply, hV, gmt20SignedUVSourceTerm, B]
    rfl
  let F : Algebra (irDim b L) →ₗ[ℂ] ℂ :=
    ((basis (irDim c L)).coord S).comp (Q.toLinearMap.comp phiEmbed.toLinearMap)
  let U (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => E) ℂ :=
    (n.factorial : ℂ)⁻¹ • F.compMultilinearMap
      (MultilinearMap.compLinearMap
        (firstSourceCumulantMultilinear (V := Fin n)
          (externalCovarianceFunctional (d := irDim b L) (Matrix.diagonal C))) (fun _ => Y))
  have hU (n : ℕ) (z : Fin n → E) :
      U n z = (n.factorial : ℂ)⁻¹ *
        F (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => Y (z i))) := by
    simp only [U, smul_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, firstSourceCumulantMultilinear_gaussian, smul_eq_mul]
  letI algebraAddGroup : IsTopologicalAddGroup (Algebra (irDim b L)) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI algebraSMul : ContinuousSMul ℂ (Algebra (irDim b L)) := algebraContinuousSMul _
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra (irDim b L) (irDim b L)) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra (irDim b L) (irDim b L)) :=
    algebraContinuousSMul _
  let p : FormalMultilinearSeries ℂ E ℂ := fun n =>
    { toMultilinearMap := U n
      cont := by
        change Continuous (fun z : Fin n → E => U n z)
        simp_rw [hU]
        exact continuous_const.mul (F.continuous_of_finiteDimensional.comp
          (referenceUV_gaussianCumulant_continuous_of_words _ _
            (fun i => Y.continuous_of_finiteDimensional.comp (continuous_apply i)))) }
  refine ⟨p, fun n z => ?_, fun n z => ?_⟩
  · change U n z = _
    simp only [hU, hY, F, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rfl
  · change U n (fun _ => z) = _
    rw [stepLogCoefficient_eq_cumulant]
    simp only [hU, hY, F, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul, smul_eq_mul]
    rfl

end TiltedIsing.Impl.RG.Weak51
