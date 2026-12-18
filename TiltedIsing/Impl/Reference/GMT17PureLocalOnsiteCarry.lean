-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-!
# Order-one integration of the prescribed local quartic

A single on-site quartic vertex propagates through the shell as its
external carry. Exact cancellation of the on-site covariance removes
its self-contractions, including the linear term of the normalization
jet in the proof of Lemma 5.22 [`lem:reference-history-derivatives`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d e : ℕ}

private theorem siteLogCoefficient_one_eq (C : Matrix (Fin d) (Fin d) ℂ) (Y : Algebra d) :
    siteLogCoefficient C Y 1 = externalCovarianceFunctional C (diagSub d Y) := by
  simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]

/-- A first connected coefficient is a linear Gaussian expectation. -/
theorem siteLogCoefficient_one_sum {ι : Type*} (s : Finset ι)
    (C : Matrix (Fin d) (Fin d) ℂ) (Y : ι → Algebra d) :
    siteLogCoefficient C (∑ i ∈ s, Y i) 1 = ∑ i ∈ s, siteLogCoefficient C (Y i) 1 := by
  simp only [siteLogCoefficient_one_eq, map_sum]

private theorem siteLogCoefficient_zeroCov_one (Y : Algebra d) :
    siteLogCoefficient 0 Y 1 = Y := by
  rw [siteLogCoefficient_one_eq]
  let B : Fin d → Fin d → ℂ := fun _ _ => 0
  have hf : firstStepGaussianLinearGeneratorMap B B = 0 := by
    simpa only [ite_self, zero_smul] using (firstStepGaussianLinearGeneratorMap_diag (d := d) 0)
  have hC : (Matrix.of fun i j : Fin d => ∑ a, ∑ b, B i a * (0 : Matrix _ _ ℂ) a b * B j b) = 0 := by
    ext i j
    simp
  have h := referenceUV_externalCovarianceFunctional_linear
    (0 : Matrix (Fin d) (Fin d) ℂ) B B (diagSub d Y)
  rw [hf, hC, diagSub, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
  have hmap : ((0 : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)).comp
      (LinearMap.prod LinearMap.id LinearMap.id) =
      LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace d) := by
    ext x <;> simp
  rw [hmap, ← one_mul (ExteriorAlgebra.map _ Y)] at h
  rw [← map_one (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d))),
    externalCovarianceFunctional_separated, TwoBlock.gaussianCovarianceFunctional_one', one_smul] at h
  exact h.symm

/-- If the field probes of a vertex have zero pulled-back covariance,
the first connected coefficient is its original external polynomial. -/
theorem siteLogCoefficient_one_map_eq_of_zero_covariance (C : Matrix (Fin e) (Fin e) ℂ)
    (B W : Fin d → Fin e → ℂ) (Y : Algebra d)
    (hC : (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) = 0) :
    siteLogCoefficient C (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y) 1 =
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y := by
  rw [siteLogCoefficient_map, hC, siteLogCoefficient_zeroCov_one]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The first connected coefficient on an on-site prescribed quartic is
exactly the quartic carry. The contribution of one prescribed endpoint to
the mass and derivative jets is therefore zero. -/
theorem siteLogCoefficient_one_derivativeSiteQuartic (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) :
    siteLogCoefficient
      (siteCov (derivativeBlack c0 L N) (derivativeWhite c0 L N)
        (P.shellCovariance c0 L k z)) (derivativeSiteQuartic N) 1 =
    derivativeSiteQuartic N := by
  classical
  let C := siteCov (derivativeBlack c0 L N) (derivativeWhite c0 L N)
    (P.shellCovariance c0 L k z)
  unfold derivativeSiteQuartic
  rw [siteLogCoefficient_one_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w : Fin 2 → ℤˣ := fun i => if i = 0 then 1 else -1
  let f (i : Fin 2) := derivativeEquiv N ((j, w i), 0)
  let B (i : Fin 2) (p : Fin (derivativeDim N)) : ℂ := if f i = p then 1 else 0
  let Z : Algebra 2 := (List.ofFn fun ℓ : Fin 4 =>
    ExteriorAlgebra.ι ℂ (if legPlus ℓ then whiteVector (if legChir ℓ = 1 then 0 else 1)
      else blackVector (if legChir ℓ = 1 then 0 else 1))).prod
  have hB : (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * B j b) = 0 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.zero_apply, B, ite_mul, zero_mul, mul_ite, mul_one,
      mul_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact P.derivativeSiteCov_samePoint_value_eq_zero c0 hc hL hN k z _ _ _
  have hf :
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B B) Z =
      (List.ofFn fun ℓ : Fin 4 => derivativeGenerator N (legPlus ℓ) (j, legChir ℓ) 0).prod := by
    simp only [Z, map_list_prod, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext ℓ
    fin_cases ℓ <;> simp [legPlus, legChir, derivativeGenerator, B, f, w,
      ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, Finset.sum_ite_eq]
  rw [← hf]
  exact siteLogCoefficient_one_map_eq_of_zero_covariance C B B Z hB

end TiltedIsing.Impl.Reference.GMT20Parameters
