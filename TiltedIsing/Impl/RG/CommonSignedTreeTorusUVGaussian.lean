-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
public import TiltedIsing.Impl.Transfer.LastModeActiveShellAbsorption
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Covariance and quadratic absorption at the first native shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The shell vacuum uses the original integrated covariance and
does not depend on the substitution for the surviving generators. The
identity is valid even at singular covariances. -/
theorem physicalTorusShellMoment_scalar {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : Algebra n) :
    grassmannScalarPart d (finiteVolumeShellMoment C ξ ψ X) =
      gaussianCovarianceFunctional C (ExteriorAlgebra.map ξ X) := by
  let P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := 0
  let J := LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d)
  have hcomp : (LinearMap.id.prodMap P).comp (ξ.prod ψ) = J.comp ξ := by
    ext x <;> rfl
  rw [← grassmannScalarPart_exteriorMap P, finiteVolumeShellMoment,
    ← externalCovarianceFunctional_naturality_of_invariant C LinearMap.id P (by simp),
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [← mul_one (ExteriorAlgebra.map J (ExteriorAlgebra.map ξ X)),
    ← map_one (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d))),
    externalCovarianceFunctional_separated, map_smul, referenceUV_scalarPart_one,
    smul_eq_mul, mul_one]

/-- At shell zero all prior scalar ratios are zero. The actual
diagonal regular covariance added to the cutoff correction gives one
covariance whose numerator is the outer low-pass minus the first
outgoing native low-pass. The identity also holds at the retained zeros. -/
theorem physicalTorusCorrection_add_firstShell {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) :
    let D := movingNativeChart O
    let Γ := torusFirstStepModePeriodLattice T
    let τ := G.flavorTwist O
    finiteVolumeBBFGridCovariance Γ τ G.grid (movingNativeCorrectionSymbol O) +
      physicalTorusGridMatrix G D 0 (fun _ => (v, 0)) =
    finiteVolumeBBFGridCovariance Γ τ G.grid (fun w q =>
      ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff D 1 q : ℝ) : ℂ) /
        localDispersion O.shell w q) := by
  intro D Γ τ
  rw [physicalTorusGridMatrix_eq_grid]
  have hτ : G.flavorTwist D = τ := rfl
  rw [hτ]
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [finiteVolumeBBFGridCovariance, Matrix.add_apply, Matrix.diagonal_apply_eq]
    let w := (G.grid i).1
    let q := finiteVolumeBBFGridMomentum Γ τ (G.grid i)
    have h : physicalShellRatio (fun _ : Fin 1 => (v, 0)) 0 = 0 := by
      simp [physicalShellRatio]
    change movingNativeCorrectionSymbol O w q +
        criticalComplexShells (physicalNativeShellChart D)
          (physicalShellRatio (fun _ : Fin 1 => (v, 0))) false 0 w q = _
    simp only [criticalComplexShells, h, Nat.zero_sub, criticalComplexCumulativeNormalization,
      jetWickAdaptedRunningMultiplier, zero_mul, add_zero, div_one,
      one_mul, Bool.false_eq_true, ite_false, add_sub_cancel]
    change movingNativeCorrectionSymbol O w q +
        (((nativeAdaptedInfraredCutoff D 0 q - nativeAdaptedInfraredCutoff D 1 q : ℝ) : ℂ) /
          localDispersion O.shell w q) = _
    simp only [movingNativeCorrectionSymbol, movingNativeCorrectionNumerator, Complex.ofReal_sub]
    rw [← add_div]
    congr 1
    ring
  · simp only [finiteVolumeBBFGridCovariance, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- Absorb a diagonal compensating quadratic into the actually integrated
covariance. Outside its support the gated jet is zero and the determinant
factor is one. The resulting covariance uses the same grid. -/
theorem physicalTorusDiagonalGaussian_absorb_of_ne_zero {n : ℕ}
    (g a : Fin n → ℂ) (hg : ∀ i, 1 + g i * a i ≠ 0) (X : Algebra n) :
    let jet i := if g i = 0 then 0 else a i
    let den i := 1 + g i * a i
    gaussianCovarianceFunctional (Matrix.diagonal g)
        (X * bilinearExp n (movingSlowJetKernel jet)) =
      (∏ i, den i) * gaussianCovarianceFunctional (Matrix.diagonal fun i => g i / den i) X := by
  classical
  intro jet den
  have hdiff (i : Fin n) : den i - 1 = g i * jet i := by
    by_cases hi : g i = 0 <;> simp [jet, den, hi]
  have hzero (i : Fin n) : g i = 0 → jet i = 0 := by
    intro hi
    simp [jet, hi]
  have h := lastMode_activeGaussian_absorption_of_nonzero g den (fun _ => 1) jet
    (fun i _ => hg i) (fun _ _ => one_ne_zero) hdiff hzero X
  have hfactor (i : Fin n) :
      (if g i = 0 then 1 else 1 / den i) = (den i)⁻¹ := by
    by_cases hi : g i = 0 <;> simp [hi, den, one_div]
  simp only [div_one, hfactor, Finset.prod_inv_distrib] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hg i)),
    one_mul]

end TiltedIsing.Impl.RG.Packet3
