-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticShellFieldTransport
import TiltedIsing.Impl.Reference.C3FixedStopGaussian

/-! # The normalized ordinary successor with a separated slow quadratic -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem logNormalized_exp_mul_of_commute {m : ℕ} (Q W : Alg m)
    (hQ : scalarPart Q = 0) (hW : scalarPart W ≠ 0)
    (hComm : Commute Q (logNormalized W)) :
    logNormalized (expTrunc Q * W) = Q + logNormalized W := by
  have hFree : scalarPart (Q + logNormalized W) = 0 := by
    rw [map_add, hQ, scalarPart_logNormalized hW, add_zero]
  have h := expTrunc_add_of_commute hComm hQ (scalarPart_logNormalized hW)
  rw [expTrunc_logNormalized hW, mul_smul_comm] at h
  have hWeight : expTrunc Q * W = scalarPart W • expTrunc (Q + logNormalized W) := by
    rw [h, smul_smul, mul_inv_cancel₀ hW, one_smul]
  rw [hWeight, logNormalized_smul hW, logNormalized_expTrunc hFree]

private theorem logNormalized_of_bilinearFactor {m : ℕ}
    (E : Algebra m →ₐ[ℂ] Alg m) (Q : Matrix (Fin m) (Fin m) ℂ)
    (X : Algebra m) (Y : Alg m) (D : ℂ) (hD : D ≠ 0) (hY : scalarPart Y ≠ 0)
    (hEq : Y = D • E (bilinearExp m Q * X)) :
    logNormalized Y = E (bilinearForm m Q) + logNormalized (E X) := by
  let W := E X
  let F := E (bilinearForm m Q)
  have hF : scalarPart F = 0 := by
    have hNil : IsNilpotent (bilinearForm m Q) := ⟨_, bilinearForm_pow_eq_zero Q⟩
    rw [scalarPart_apply]
    exact isNilpotent_iff_eq_zero.mp ((hNil.map E).map ExteriorAlgebra.algebraMapInv)
  have hExp : E (bilinearExp m Q) = expTrunc F := by
    rw [bilinearExp_eq_finiteExp (d := 4*m+2) _ (by omega)]
    simp only [finiteExp, expTrunc, F, map_sum, map_smul, map_pow]
  have hY' : Y = D • (expTrunc F * W) := by
    rw [hEq, map_mul, hExp]
  have hW : scalarPart W ≠ 0 := by
    intro hw
    apply hY
    rw [hY', map_smul, scalarPart_mul, hw, mul_zero, smul_zero]
  have hComm : Commute F (logNormalized W) := by
    have hR : ∀ X, Commute F (E X) := fun X => (bilinearForm_commute Q X).map E
    let N := (scalarPart W)⁻¹ • X - 1
    have hN : (scalarPart W)⁻¹ • W - 1 = E N := by
      simp only [N, W, map_sub, map_smul, map_one]
    rw [logNormalized, hN]
    refine Commute.sum_right _ _ _ ?_
    intro k _
    rw [← map_pow, ← map_smul]
    exact hR _
  rw [hY', logNormalized_smul hD, logNormalized_exp_mul_of_commute F W hF hW hComm]

/-- Removing the compensated kinetic term from the native Gaussian
step separates a finite slow quadratic from the connected ordinary
logarithm. The ordinary logarithm retains the rescaled external legs. -/
theorem packet7C3ShellLog_eq_diagonalAbsorption_of_guard
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ)
    (z a : ℂ) (hz : ‖z‖ < 1) (ha : a^2 = (1+z)⁻¹)
    (V : Alg (irDim c L)) (hV : scalarPart V = 0) :
    let m := irDim c L
    let mode := (irEquiv c L).symm
    let μ i := P.dispersion (mode i).2 (P.modeMomentum L (mode i).1.val) / (L : ℂ)^2
    let χ k i := (P.irCutoff c k (adaptedMode L (mode i).1.val) : ℂ)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let d i := (1 + z * χ (j+1) i) / (1 + z * χ j i)
    let R := firstStepGaussianLinearGeneratorMap (Matrix.diagonal fun i => (d i)⁻¹)
      (Matrix.diagonal fun i => (d i)⁻¹)
    let S : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m := a • LinearMap.id
    let E := phiEmbed.comp (ExteriorAlgebra.map ((packet7C3ColourToSlow m).comp S))
    let Q := Matrix.diagonal fun i => -(z * μ i) / d i
    let Y := partialWick (P.shellCovariance c L j z)
      (expTrunc (substitute (gmt20NativeShellInput P c L z V)))
    (∀ u : Finset (Fin (4*m)), ¬ Even u.card → (basis m).repr (V-K) u = 0) →
    scalarPart Y ≠ 0 →
    logNormalized Y = E (bilinearForm m Q) +
      logNormalized (E (finiteVolumeShellMoment
        (Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z))
        LinearMap.id R (gmt20NativeUVBareColourMap m (expTrunc V)))) := by
  intro m mode μ χ K d R S E Q Y he hY
  let X := finiteVolumeShellMoment (Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z))
    LinearMap.id R (gmt20NativeUVBareColourMap m (expTrunc V))
  have hW0 (k i) : 1 + z * χ k i ≠ 0 :=
    packet7C3_ratioGuard P c k z hz (adaptedMode L (mode i).1.val)
  have hDet : (∏ i, d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hW0 (j+1) i) (hW0 j i)
  refine logNormalized_of_bilinearFactor E Q X Y _ hDet hY ?_
  simp only [E, AlgHom.comp_apply, X, Q, Y]
  exact packet7C3ShellWeight_eq_diagonalAbsorption P c L hL j z a hz ha V hV he

end TiltedIsing.Impl.Reference
