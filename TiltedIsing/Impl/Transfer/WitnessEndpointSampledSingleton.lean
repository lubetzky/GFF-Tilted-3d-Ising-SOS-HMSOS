-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointActualScalarHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.Transfer.WitnessEndpointStoppedScalarGeometric
import TiltedIsing.Impl.Transfer.WitnessEndpointBarePeriodizedReadout
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # The carry of the actual sampled endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

private theorem sampledSingleton_zeroCovariance {n d : ℕ} (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (0 : Matrix (Fin n) (Fin n) ℂ) X =
      ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace n) (GeneratorSpace d)) X := by
  let P := LinearMap.snd ℂ (GeneratorSpace n) (GeneratorSpace d)
  have hinl : P.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) = 0 := rfl
  have hinr : P.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) = LinearMap.id := rfl
  have h :
      externalCovarianceFunctional (0 : Matrix (Fin n) (Fin n) ℂ) =
        (ExteriorAlgebra.map P).toLinearMap := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, v, _, _, rfl⟩
    rw [AlgHom.toLinearMap_apply, gaussianExternalWord, externalCovarianceFunctional_separated,
      map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinl,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinr, ExteriorAlgebra.map_id,
      AlgHom.id_apply]
    have hm (j : ℕ) (x : Fin j → GeneratorSpace n) :
        ExteriorAlgebra.map (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
          (ExteriorAlgebra.ιMulti ℂ j x) = (0 : ℂ) ^ j • (1 : Algebra d) := by
      rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_apply]
      simp only [Function.comp_apply, LinearMap.zero_apply, map_zero,
        List.ofFn_const, List.prod_replicate, Algebra.smul_def, map_pow, mul_one]
    have hword : ExteriorAlgebra.map (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
        (gaussianColourWord b w) =
          ((0 : ℂ) ^ r • (1 : Algebra d)) * ((0 : ℂ) ^ s • (1 : Algebra d)) := by
      rw [gaussianColourWord, map_mul, hm, hm]
    rw [hword]
    by_cases he : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord]
      cases r with
      | zero => simp [pairNormalization, Matrix.det_fin_zero]
      | succ r =>
        have hz : (0 : Matrix (Fin n) (Fin n) ℂ).submatrix b w = 0 := by
          ext i j
          rfl
        simp [hz]
    · rw [gaussianCovarianceFunctional_unbalanced _ _ _ he]
      cases r <;> cases s <;> simp_all
  exact LinearMap.congr_fun h X

/-- The actual first marked order has a carry given by rescaling and
restricting the incoming endpoint. The difference of the two Gaussian
functionals isolates the nonempty fast contractions. For the scalar-free
history, the carry makes zero contribution to the vacuum increment
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedSingleton_eq_carry_add_contractions
    {d : ℕ} (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (j : ℕ) (U : Algebra d) :
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let W := E j (R j)
    let mark := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • W) 1) 0
    let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P)
    let contraction := (externalCovarianceFunctional (d := d) (C j) -
      externalCovarianceFunctional (d := d) (0 : Matrix (Fin d) (Fin d) ℂ)) (lift W)
    let carry := ExteriorAlgebra.map P W
    mark = carry + contraction ∧
      grassmannScalarPart d mark = grassmannScalarPart d contraction ∧
      mark - grassmannScalarPart d mark • 1 =
        carry + (contraction - grassmannScalarPart d contraction • 1) := by
  intro E P R W mark lift contraction carry
  have hzero : externalCovarianceFunctional (0 : Matrix (Fin d) (Fin d) ℂ) (lift W) = carry := by
    rw [sampledSingleton_zeroCovariance]
    change ((ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace d) (GeneratorSpace d))).comp lift)
      W = _
    rw [ExteriorAlgebra.map_comp_map]
    rfl
  have hmark : mark = carry + contraction := by
    have h : mark = externalCovarianceFunctional (C j) (lift W) :=
      (witnessEndpoint_bareLogOrderOne_hasDerivAt (C j) P (E j U) W).deriv
    rw [h]
    dsimp only [contraction]
    rw [LinearMap.sub_apply, hzero]
    abel
  have hcarry : grassmannScalarPart d carry = 0 := by
    rw [grassmannScalarPart_exteriorMap, grassmannScalarPart_exteriorMap]
    exact witnessEndpoint_scalarFreeHistory_scalar_eq_zero C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀ j
  have hscalar : grassmannScalarPart d mark = grassmannScalarPart d contraction := by
    rw [hmark, map_add, hcarry, zero_add]
  exact ⟨hmark, hscalar, by rw [hscalar, hmark, add_sub_assoc]⟩

end TiltedIsing.Impl.Transfer
