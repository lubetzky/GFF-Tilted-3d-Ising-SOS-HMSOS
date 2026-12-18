-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardKineticCompensation
public import TiltedIsing.Impl.Reference.C3WardShellComposition
import all TiltedIsing.Impl.Reference.C3FixedStopGaussian
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import TiltedIsing.Impl.Transfer.WitnessFirstIntegration
import Mathlib.Tactic

/-! # The retained and dressed C.3 moments at one stop

Absorption of the actual kinetic quadratic followed by the finite field
change acts on all four labelled moments with one determinant factor.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Transfer GMT20Parameters TwoBlock

private theorem wardScalar_rescale {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : ℂ) (X : Alg m) :
    let F := gmt20NativeUVBareColourMap m
    gaussianCovarianceFunctional C (F (torus (fun _ => a) X)) =
      gaussianCovarianceFunctional (a^2 • C) (F X) := by
  classical
  intro F
  let B (i j : Fin m) := if i = j then a else 0
  let L := firstStepGaussianLinearGeneratorMap B B
  have hL : L = a • LinearMap.id := by
    apply colourGen_ext
    · intro i
      simp [L, B, firstStepGaussianLinearGeneratorMap_black, ite_smul]
    · intro i
      simp [L, B, firstStepGaussianLinearGeneratorMap_white, ite_smul]
  have hdiag : diagGen (fun _ : Fin (4*m) => a) = a • LinearMap.id := by
    ext x j
    rfl
  have hmap : F (torus (fun _ => a) X) = ExteriorAlgebra.map L (F X) := by
    simp only [F, gmt20NativeUVBareColourMap, torus, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hdiag, hL]
    congr 2
    ext x
    simp
  have hC : (Matrix.of fun i j => ∑ p, ∑ q, B i p * C p q * B j q) = a^2 • C := by
    ext i j
    simp only [B, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h := LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C B B) (F X)
  change gaussianCovarianceFunctional C (ExteriorAlgebra.map L (F X)) =
    gaussianCovarianceFunctional _ (F X) at h
  rwa [← hmap, hC] at h

private theorem wardScalar_moment {m : ℕ} (C : Fin m → ℂ) (V X : Alg m) :
    let F := gmt20NativeUVBareColourMap m
    scalarPart (partialWick C (expTrunc (substitute V) * substitute X)) =
      gaussianCovarianceFunctional (Matrix.diagonal C) (F (expTrunc V * X)) := by
  intro F
  have h := partialWick_vacuum_moment C (expTrunc V * X) 1
  have hsub : substitute (expTrunc V) = expTrunc (substitute V) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  simpa only [pow_one, map_mul substitute, hsub] using h

private theorem ward_compensatedExponent {m n : ℕ} (F : Alg m →ₐ[ℂ] Algebra n)
    (V K X : Alg m) (J : Matrix (Fin n) (Fin n) ℂ)
    (hV : scalarPart V = 0) (hK : scalarPart K = 0) (hJ : bilinearForm n J = -F K) :
    F (expTrunc V * X) * bilinearExp n J = F (expTrunc (V-K) * X) := by
  have hVK : scalarPart (V-K) = 0 := by rw [map_sub, hV, hK, sub_zero]
  have hB := witness_map_bilinearExp (AlgHom.id ℂ (Algebra n)) J
  simp only [AlgHom.id_apply] at hB
  rw [map_mul F, mul_assoc, (bilinearExp_commute J (F X)).eq.symm, ← mul_assoc, hB,
    expTrunc_eq_exp hV, (isNilpotent_of_scalarPart_eq_zero hV).map_exp F]
  have hsum : F V + bilinearForm n J = F (V-K) := by rw [hJ, map_sub, sub_eq_add_neg]
  rw [← IsNilpotent.exp_add_of_commute (bilinearForm_commute J (F V)).symm
    ((isNilpotent_of_scalarPart_eq_zero hV).map F) ⟨_, bilinearForm_pow_eq_zero J⟩, hsum,
    map_mul F, expTrunc_eq_exp hVK, (isNilpotent_of_scalarPart_eq_zero hVK).map_exp F]

private theorem wardDressedMoment_of_covariance {m : ℕ} (χ μ C₀ C : Fin m → ℂ)
    (z a : ℂ) (V K X : Alg m) (hμ : ∀ i, μ i ≠ 0) (hz : ∀ i, 1 + z * χ i ≠ 0)
    (hC₀ : (fun i => χ i / μ i) = C₀)
    (hC : Matrix.diagonal (fun i => χ i / ((1 + z * χ i) * μ i)) = a^2 • Matrix.diagonal C)
    (hV : scalarPart V = 0) (hK : scalarPart K = 0)
    (hk : gmt20NativeUVBareColourMap m K = bilinearForm m (movingSlowJetKernel fun i => z * μ i)) :
    let R := torus (fun _ => a)
    scalarPart (partialWick C₀ (expTrunc (substitute V) * substitute X)) =
      (∏ i, (1+z*χ i)) *
        scalarPart (partialWick C (expTrunc (substitute (R (V-K))) * substitute (R X))) := by
  intro R
  let F := gmt20NativeUVBareColourMap m
  let J := movingSlowJetKernel fun i => -(z * μ i)
  have hj : bilinearForm m J = -F K := by
    change _ = -gmt20NativeUVBareColourMap m K
    rw [hk]
    simp [J, movingSlowJetKernel, bilinearForm, Matrix.diagonal_apply, ite_smul, Finset.sum_neg_distrib]
  have hEq := ward_compensatedExponent F V K X J hV hK hj
  have h := packet7C3WardGaussian_absorb_full_kinetic χ μ z hμ hz (F (expTrunc V * X))
  change gaussianCovarianceFunctional (Matrix.diagonal (fun i => χ i / μ i)) (F (expTrunc V * X)) =
    _ * gaussianCovarianceFunctional (Matrix.diagonal (fun i => χ i / ((1 + z * χ i) * μ i)))
      (F (expTrunc V * X) * bilinearExp m J) at h
  rw [hC₀, hC, hEq] at h
  have ht := wardScalar_rescale (Matrix.diagonal C) a (expTrunc (V-K) * X)
  change gaussianCovarianceFunctional (Matrix.diagonal C) (F (R (expTrunc (V-K) * X))) = _ at ht
  rw [← ht] at h
  have hR : R (expTrunc (V-K)) = expTrunc (R (V-K)) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  rw [map_mul R, hR] at h
  rw [wardScalar_moment C₀ V X, wardScalar_moment C (R (V-K)) (R X)]
  exact h

/-- On the selected chart, the retained moment equals the dressed
moment in the new field units times the single vacuum determinant.
This applies to the ordinary polynomial, both linear marked
polynomials and the mixed marked polynomial. -/
theorem packet7C3WardDressedMoment_eq_of_fieldSubstitution
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (z a : ℂ) (hz : ‖z‖ < 1) (ha : a^2 = (1+z)⁻¹)
    (V X : Alg (irDim (packet7InitialRadius G) L)) (hV : scalarPart V = 0) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let C := P.shellCovariance c L j z + packet7C3RetainedCovariance G L (j+1)
    let χ i := (P.irCutoff c j (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let R := torus (fun _ => a)
    scalarPart (partialWick (packet7C3RetainedCovariance G L j)
        (expTrunc (substitute V) * substitute X)) =
      (∏ i, (1+z*χ i)) *
        scalarPart (partialWick C (expTrunc (substitute (R (V-K))) * substitute (R X))) := by
  intro P c C χ K R
  let m := irDim c L
  let p (i : Fin m) := (irEquiv c L).symm i
  let q (i : Fin m) := adaptedMode L (p i).1.val
  let d (i : Fin m) := P.dispersion (p i).2 (P.modeMomentum L (p i).1.val)
  let μ (i : Fin m) := d i / (L : ℂ)^2
  have hL₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have hd (i : Fin m) : d i ≠ 0 := P.dispersion_modeMomentum_ne_zero hL (p i).2 (p i).1.val
  have hμ (i : Fin m) : μ i ≠ 0 := div_ne_zero (hd i) hL₂
  have hC₀ : (fun i => χ i / μ i) = packet7C3RetainedCovariance G L j := by
    funext i
    change χ i / (d i / (L : ℂ)^2) = (L : ℂ)^2 * χ i / d i
    rw [div_div_eq_mul_div, mul_comm (χ i)]
  have hC : Matrix.diagonal (fun i => χ i / ((1 + z * χ i) * μ i)) = a^2 • Matrix.diagonal C := by
    ext i k
    by_cases hik : i = k
    · subst k
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, ha]
      have h := retained_absorption_mode P c L j (q i) (d i) z hL₂ (hd i) hz
      exact h.trans (by rw [div_eq_mul_inv, mul_comm]; rfl)
    · simp [hik]
  exact wardDressedMoment_of_covariance χ μ (packet7C3RetainedCovariance G L j) C z a V K X
    hμ (fun i => packet7C3_ratioGuard P c j z hz (q i)) hC₀ hC hV
    (scalarPart_localQuadratic c L _ _) (packet7C3WardKinetic_colourForm P c L z)

end TiltedIsing.Impl.Reference
