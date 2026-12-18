-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointScalarShells
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import Mathlib.Analysis.Calculus.Deriv.Inv
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Linearization of the actual normalized finite-volume shell -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

private theorem normalizedQuotient_probe_hasDerivAt {d : ℕ}
    (R S : Algebra d) (hR : IsUnit R) (L : Algebra d →ₗ[ℂ] ℂ) :
    let a := grassmannScalarPart d
    let E := Ring.inverse R * S
    HasDerivAt
      (fun t : ℂ => L ((a (R + t • S))⁻¹ • (R + t • S)))
      (L ((a R)⁻¹ • R * (E - a E • 1))) 0 := by
  intro a E
  let s := a R
  let u := a S
  have hRE : R * E = S := by
    dsimp only [E]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hR, one_mul]
  have hsu : u = s * a E := by
    change a S = a R * a E
    rw [← hRE, show a = grassmannScalarPart d from rfl, grassmannScalarPart_eq_augmentation]
    exact map_mul (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) R E
  have hs : s ≠ 0 := by
    change grassmannScalarPart d R ≠ 0
    rw [grassmannScalarPart_eq_augmentation]
    exact (hR.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)).ne_zero
  have hu : HasDerivAt (fun t : ℂ => s + t * u) u 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const u).const_add s
  have hS : HasDerivAt (fun t : ℂ => L R + t * L S) (L S) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (L S)).const_add (L R)
  have h : HasDerivAt (fun t : ℂ => (L R + t * L S) / (s + t * u))
      ((L S * s - L R * u) / s^2) 0 := by
    simpa only [zero_mul, add_zero] using hS.fun_div hu
      (by simpa only [zero_mul, add_zero] using hs)
  have huinv : -u / s^2 = -(s⁻¹ * a E) := by
    rw [hsu]
    field_simp
  have he : (s⁻¹ • R) * (E - a E • 1) = s⁻¹ • S + (-u / s^2) • R := by
    rw [huinv, smul_mul_assoc, mul_sub, mul_smul_comm, hRE, mul_one,
      smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have hfun : (fun t : ℂ => L ((a (R + t • S))⁻¹ • (R + t • S))) =
      fun t => (L R + t * L S) / (s + t * u) := by
    funext t
    simp only [map_add, map_smul, smul_eq_mul, div_eq_mul_inv, s, u]
    exact mul_comm _ _
  rw [hfun, he, map_add, map_smul, map_smul]
  convert h using 1
  change s⁻¹ * L S + (-u / s^2) * L R = (L S * s - L R * u) / s^2
  field_simp
  ring

/-- Statement for the algebraic part of the single-endpoint shell update
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The insertion has first-order partition coefficient
`Q * Z`. The zero-source shell uses the prescribed correction `A` and the
same integrated and retained field substitutions in both source coefficients.
Its zero-source output is invertible. On every linear coefficient probe,
the derivative of the actual scalar-normalized partition is the normalized
zero-source partition times the Gaussian quotient with its scalar removed. -/
theorem witnessEndpoint_normalizedPartition_probe_hasDerivAt_of_unit {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A Z Q : Algebra n)
    (hunit : IsUnit (finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A))) :
    let ι := ExteriorAlgebra.map (ξ.prod ψ)
    let E := witnessEndpointGaussianStep C ι (ι (Z * IsNilpotent.exp A)) Q
    ∀ (L : Algebra d →ₗ[ℂ] ℂ), HasDerivAt
      (fun t : ℂ => L (finiteVolumeNormalizedPartitionStep C ξ ψ A (Z + t • (Q * Z))))
      (L (finiteVolumeNormalizedPartitionStep C ξ ψ A Z *
        (E - (grassmannScalarPart d E) • 1))) 0 := by
  intro ι E L
  let R := finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)
  let S := finiteVolumeShellMoment C ξ ψ ((Q * Z) * IsNilpotent.exp A)
  have hE : E = Ring.inverse R * S := by
    change Ring.inverse R * externalCovarianceFunctional C (ι Q * ι (Z * IsNilpotent.exp A)) = _
    rw [← map_mul, ← mul_assoc]
    rfl
  have hlin (t : ℂ) : finiteVolumeShellMoment C ξ ψ
      ((Z + t • (Q * Z)) * IsNilpotent.exp A) = R + t • S := by
    simp only [R, S, finiteVolumeShellMoment, add_mul, smul_mul_assoc, map_add, map_smul]
  have hfun : (fun t : ℂ => L (finiteVolumeNormalizedPartitionStep C ξ ψ A (Z + t • (Q * Z)))) =
      fun t => L ((grassmannScalarPart d (R + t • S))⁻¹ • (R + t • S)) := by
    funext t
    unfold finiteVolumeNormalizedPartitionStep
    rw [hlin]
  rw [hfun, hE]
  exact normalizedQuotient_probe_hasDerivAt R S hunit L

end TiltedIsing.Impl.Transfer
