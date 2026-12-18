-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticDiagonalAbsorption
public import TiltedIsing.Impl.Reference.C3WardShellVacuumCompensation
import all TiltedIsing.Impl.Reference.C3WardDressedMoments
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant

/-! # Field-valued kinetic compensation on the actual C.3 shell -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Restore the interleaved slow Fourier coordinates from the ordered
black and white blocks used by the diagonal Gaussian. -/
@[expose] noncomputable def packet7C3ColourToSlow (m : ℕ) :
    GeneratorSpace m →ₗ[ℂ] GeneratorSpace m :=
  SiteCluster.extSiteMap (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)

private theorem colourToSlow_black {m : ℕ} (i : Fin m) :
    packet7C3ColourToSlow m (blackVector i) = phiGen (Pi.single (phiIdx i false) 1) := by
  classical
  let j : Fin (2*m) := i.castLE (by omega)
  have hj : j.val < m := i.isLt
  rw [show blackVector i = Pi.basisFun ℂ _ j from (Pi.basisFun_apply ℂ _ j).symm,
    packet7C3ColourToSlow, SiteCluster.extSiteMap, Module.Basis.constr_basis, dite_eq_left hj]
  have he : (⟨j.val,hj⟩ : Fin m) = i := rfl
  simp only [he, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem colourToSlow_white {m : ℕ} (i : Fin m) :
    packet7C3ColourToSlow m (whiteVector i) = phiGen (Pi.single (phiIdx i true) 1) := by
  classical
  let j : Fin (2*m) := ⟨m + i.val, by omega⟩
  have hj : ¬ j.val < m := by dsimp [j]; omega
  rw [show whiteVector i = Pi.basisFun ℂ _ j from (Pi.basisFun_apply ℂ _ j).symm,
    packet7C3ColourToSlow, SiteCluster.extSiteMap, Module.Basis.constr_basis, dite_eq_right hj]
  have he : (⟨j.val-m, by have := j.isLt; omega⟩ : Fin m) = i := by
    apply Fin.ext
    simp [j]
  simp only [he, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem splitSubstitute_eq_colourDiagonal {m : ℕ} (Y : Alg m) :
    splitAlg (substitute Y) =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod
        (packet7C3ColourToSlow m)) (gmt20NativeUVBareColourMap m Y) := by
  have h : (xiGen.prod phiGen).comp (shiftGen (m := m)) =
      ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod
        (packet7C3ColourToSlow m)).comp (xiGen.comp shiftGen) := by
    apply (Pi.basisFun ℂ (Fin (4*m))).ext
    intro i
    rw [← single_eq_basisFun]
    obtain ⟨i,p,rfl⟩ | ⟨i,p,rfl⟩ := phi_or_xi i
    · have hp := split_shift_phiIdx i p
      have hx := congrArg Prod.fst hp
      change xiGen (shiftGen (Pi.single (phiIdx i p) 1)) = _ at hx
      simp only [LinearMap.comp_apply, hp, LinearMap.prod_apply, Function.prod_def,
        LinearMap.id_apply, hx]
      cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        colourToSlow_black, colourToSlow_white]
    · have hxi : shiftGen (Pi.single (xiIdx i p) 1) = 0 := by
        rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dite_eq_right]
        simp only [xiIdx]
        omega
      simp only [LinearMap.comp_apply, hxi, map_zero]
  simp only [splitAlg, substitute, gmt20NativeUVBareColourMap, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, h]

private theorem colourDiagonal_rescale {m : ℕ} (a : ℂ) (C : Fin m → ℂ) (Z : Algebra m) :
    let S : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m := a • LinearMap.id
    finiteVolumeShellMoment (Matrix.diagonal C) S S Z =
      ExteriorAlgebra.map S
        (finiteVolumeShellMoment (Matrix.diagonal fun i => a^2 * C i) LinearMap.id LinearMap.id Z) := by
  intro S
  classical
  let B (i j : Fin m) : ℂ := if i = j then a else 0
  have hS : firstStepGaussianLinearGeneratorMap B B = S := by
    apply colourGen_ext
    · intro i
      simp [B, S, firstStepGaussianLinearGeneratorMap_black, ite_smul]
    · intro i
      simp [B, S, firstStepGaussianLinearGeneratorMap_white, ite_smul]
  have hC : (Matrix.of fun i j => ∑ p, ∑ q, B i p * Matrix.diagonal C p q * B j q) =
      Matrix.diagonal (fun i => a^2 * C i) := by
    ext i j
    simp only [Matrix.of_apply, B, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.mem_univ, ite_true, Finset.sum_ite_eq]
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      ring
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, mul_zero, zero_mul]
  have hProd : S.prod S = (S.prodMap S).comp
      ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod LinearMap.id) := by
    ext v <;> rfl
  rw [finiteVolumeShellMoment, hProd, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    ← hS, externalCovarianceFunctional_colourLinear_naturality, hC, finiteVolumeShellMoment]

/-- The actual absorbed ordinary shell weight in colour coordinates.
After moving its kinetic quadratic into the Gaussian, its covariance is
the outgoing-cutoff covariance and each surviving field has the inverse
mode denominator. The isolated slow quadratic remains in the weight. -/
theorem packet7C3ShellWeight_eq_diagonalAbsorption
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
    (∀ u : Finset (Fin (4*m)), ¬ Even u.card → (basis m).repr (V-K) u = 0) →
    partialWick (P.shellCovariance c L j z)
        (expTrunc (substitute (gmt20NativeShellInput P c L z V))) =
      (∏ i, d i) • phiEmbed (ExteriorAlgebra.map ((packet7C3ColourToSlow m).comp S)
        (bilinearExp m (Matrix.diagonal fun i => -(z * μ i) / d i) *
          finiteVolumeShellMoment (Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z))
            LinearMap.id R (gmt20NativeUVBareColourMap m (expTrunc V)))) := by
  intro m mode μ χ K d R S he
  let F := gmt20NativeUVBareColourMap m
  let C := P.shellCovariance c L j z
  let T := torus (fun _ : Fin (4*m) => a)
  let J := Matrix.diagonal (fun i => -(z * μ i))
  have hRescale : T (V-K) = gmt20NativeShellInput P c L z V := by
    rw [show T (V-K) = rescaleEven (a^2) (V-K) from
      (packet7C3Ward_rescaleEven_eq_substitution a _ he).symm, ha]
    rfl
  have hF (Y : Alg m) : F (T Y) = ExteriorAlgebra.map S (F Y) := by
    have hDiag : diagGen (fun _ : Fin (4*m) => a) = a • LinearMap.id := by
      ext x k
      rfl
    have hLin : (xiGen.comp (shiftGen (m := m))).comp (a • LinearMap.id) =
        S.comp (xiGen.comp shiftGen) := by
      ext x k
      simp only [S, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    simp only [F, gmt20NativeUVBareColourMap, T, torus, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hDiag, hLin]
  have hA k i : 1 + z * χ k i ≠ 0 :=
    packet7C3_ratioGuard P c k z hz (adaptedMode L (mode i).1.val)
  have hOne : (1 : ℂ) + z ≠ 0 := by
    intro h
    have e : z = -1 := eq_neg_of_add_eq_zero_right h
    simp [e] at hz
  have hμ i : μ i ≠ 0 := div_ne_zero (P.dispersion_modeMomentum_ne_zero hL _ _)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
  let C' i := a^2 * C i
  have hMode (i : Fin m) : C' i =
      (χ j i - χ (j+1) i) / ((1 + z * χ j i) * μ i) := by
    have hDiff : (P.irShell c j (adaptedMode L (mode i).1.val) : ℂ) =
        χ j i - χ (j+1) i := Complex.ofReal_sub _ _
    have hL₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
    change a^2 * ((L : ℂ)^2 *
      ((P.irShell c j (adaptedMode L (mode i).1.val) : ℂ) * (1+z) / (1 + z * χ j i)) /
      P.dispersion (mode i).2 (P.modeMomentum L (mode i).1.val)) = _
    rw [ha, hDiff]
    dsimp only [μ]
    field_simp [hL₂, hOne, hA, P.dispersion_modeMomentum_ne_zero hL]
  have hD (i : Fin m) : 1 + (-(z * μ i)) * C' i = d i := by
    rw [hMode]
    dsimp only [d]
    field_simp [hA, hμ]
    <;> ring
  have hCov : (fun i => C' i / d i) = packet7C3WardShellVacuumCovariance P c L j z := by
    funext i
    change C' i / d i =
      (P.irShell c j (adaptedMode L (mode i).1.val) : ℂ) / (1 + z * χ (j+1) i) / μ i
    rw [hMode, show (P.irShell c j (adaptedMode L (mode i).1.val) : ℂ) =
      χ j i - χ (j+1) i from Complex.ofReal_sub _ _]
    dsimp only [d]
    have hAj : 1 + χ j i * z ≠ 0 := by simpa only [mul_comm (χ j i) z] using hA j i
    have hNext : 1 + χ (j+1) i * z ≠ 0 := by
      simpa only [mul_comm (χ (j+1) i) z] using hA (j+1) i
    field_simp [hA, hμ] <;> field_simp [hAj, hNext]
  have hK : bilinearForm m J = -F K := by
    change _ = -gmt20NativeUVBareColourMap m K
    rw [packet7C3WardKinetic_colourForm P c L z]
    simp [J, movingSlowJetKernel, bilinearForm, Matrix.diagonal_apply, ite_smul,
      Finset.sum_neg_distrib, μ, mode]
    rfl
  have hExp : F (expTrunc (V-K)) = F (expTrunc V) * bilinearExp m J := by
    simpa only [mul_one] using (ward_compensatedExponent F V K 1 J hV
      (scalarPart_localQuadratic c L _ _) hK).symm
  have hWeight : partialWick C (expTrunc (substitute (T (V-K)))) =
      phiEmbed (ExteriorAlgebra.map (packet7C3ColourToSlow m)
        (finiteVolumeShellMoment (Matrix.diagonal C) S S (F (expTrunc (V-K))))) := by
    have hSub (Y : Alg m) : expTrunc (substitute Y) = substitute (expTrunc Y) := by
      simp only [expTrunc, map_sum, map_smul, map_pow]
    have hT : expTrunc (T (V-K)) = T (expTrunc (V-K)) := by
      simp only [expTrunc, map_sum, map_smul, map_pow]
    rw [hSub, partialWick_eq_external, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, splitSubstitute_eq_colourDiagonal, hT,
      show gmt20NativeUVBareColourMap m (T (expTrunc (V-K))) =
        ExteriorAlgebra.map S (F (expTrunc (V-K))) from hF _, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hProd :
        ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod
          (packet7C3ColourToSlow m)).comp S =
        ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap
          (packet7C3ColourToSlow m)).comp (S.prod S) := by
      ext v <;> rfl
    rw [hProd, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_map_external, finiteVolumeShellMoment]
  rw [← hRescale, hWeight, colourDiagonal_rescale, hExp]
  have H := packet7C3_diagonalAbsorption C' (fun i => -(z * μ i)) (F (expTrunc V))
    (fun i => (hD i).trans_ne (div_ne_zero (hA (j+1) i) (hA j i)))
  dsimp only at H
  simp_rw [hD] at H
  rw [hCov] at H
  change finiteVolumeShellMoment (Matrix.diagonal C') LinearMap.id LinearMap.id
      (F (expTrunc V) * bilinearExp m J) = _ at H
  rw [H, map_smul, map_smul, map_smul, ← ExteriorAlgebra.map_comp_map]
  rfl

end TiltedIsing.Impl.Reference
