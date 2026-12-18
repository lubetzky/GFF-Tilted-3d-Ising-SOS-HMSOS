-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
public import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.RG.JetKernelOneStepDifferential
import Mathlib.Tactic

/-! # The singleton-marked coefficient of a physical grid shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- At every positive Taylor order the derivative of the actual finite-grid
logarithm along the incoming endpoint (Q) is the cumulant sum with one
marked vertex. The entire external polynomial is retained, so this identity
applies both to the scalar increment and to the positive-degree output.
The Gaussian covariance may be singular (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellGridLogOrder_hasDerivAt {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (V Q : Algebra d) (r : ℕ) :
    let F := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ •
        ∑ j : Fin (r + 1), gaussianCovarianceJointCumulant C
          (fun i => F (Function.update (fun _ => V) j Q i))) 0 := by
  classical
  intro F
  let E := externalCovarianceFunctional (d := d) C
  let m := firstSourceCumulantMultilinear (V := Fin (r + 1)) E
  let b := monomialBasis d
  let M := m.compLinearMap (fun _ => F.toLinearMap)
  have hM : Continuous M := by
    have he (x : Fin (r + 1) → Algebra d) :
        M x = ∑ a : Fin (r + 1) → Finset (Fin (2 * d)),
          (∏ i, b.coord (a i) (x i)) • M (fun i => b (a i)) := by
      have hx : x = fun i => ∑ a, b.coord a (x i) • b a :=
        funext fun i => (b.sum_repr (x i)).symm
      conv_lhs => rw [hx]
      rw [M.map_sum]
      simp only [M.map_smul_univ]
    have hcont : Continuous (fun x : Fin (r + 1) → Algebra d =>
        ∑ a : Fin (r + 1) → Finset (Fin (2 * d)),
          (∏ i, b.coord (a i) (x i)) • M (fun i => b (a i))) :=
      continuous_finsetSum _ fun a _ =>
        (continuous_finsetProd _ fun i _ =>
          (b.coord (a i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul
          continuous_const
    exact (funext he).symm ▸ hcont
  let B : ContinuousMultilinearMap ℂ
      (fun _ : Fin (r + 1) => Algebra d) (Algebra d) := ⟨M, hM⟩
  have hpath : HasDerivAt (fun t : ℂ => V + t • Q) Q 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const Q).const_add V)
  have h := (jetKernelOneStep_hasFDerivAt_diagonal B V).comp_hasDerivAt_of_eq 0 hpath
    (by simp)
  have horder (X : Algebra d) :
      finiteVolumeBBFGridLogCoefficient C P X (r + 1) =
        (((r + 1).factorial : ℂ)⁻¹) • B (fun _ => X) := by
    have hseries : firstSourceExternalMomentSeries (E.comp F.toLinearMap) X =
        firstSourceExternalMomentSeries E (F X) := by
      ext j
      simp [firstSourceExternalMomentSeries, map_pow]
    unfold finiteVolumeBBFGridLogCoefficient
    change firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (E.comp F.toLinearMap) X) (r + 1) = _
    rw [hseries]
    change _ = _ • m (fun _ => F X)
    rw [firstSourceCumulantMultilinear_gaussian, firstSourceGaussianRepeatedCumulant_log_coefficient,
      smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (r + 1)), one_smul]
  simp_rw [horder]
  refine (h.const_smul (((r + 1).factorial : ℂ)⁻¹)).congr_deriv ?_
  rw [jetKernelOneStepDiagonalDerivative_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (firstSourceCumulantMultilinear_gaussian C
    (fun i : Fin (r + 1) => F (Function.update (fun _ => V) j Q i)))

end TiltedIsing.Impl.Transfer
