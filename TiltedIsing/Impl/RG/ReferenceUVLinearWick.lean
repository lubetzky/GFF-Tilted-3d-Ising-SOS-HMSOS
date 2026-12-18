-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic

/-! # Wick determinants for linear Fourier probes

Pointwise position fields are finite linear
combinations of Fourier generators. The basis-label Wick theorem
extends to those combinations by multilinearity in both colours.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Extend a family of colour generators linearly to a Fourier probe. -/
@[expose] noncomputable def referenceUV_colourLinear {n : ℕ} (v : Fin n → GeneratorSpace n) :
    (Fin n → ℂ) →ₗ[ℂ] GeneratorSpace n :=
  (Pi.basisFun ℂ (Fin n)).constr ℂ v

private theorem referenceUV_colourLinear_basis {n : ℕ} (v : Fin n → GeneratorSpace n)
    (k : Fin n) :
    referenceUV_colourLinear v (Pi.basisFun ℂ (Fin n) k) = v k := by
  exact Module.Basis.constr_basis _ _ _ _

private noncomputable def referenceUV_leftRows {n q : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (w : Fin q → Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
  LinearMap.pi fun j => ∑ k, (∑ l, C k l * w j l) • LinearMap.proj k

private noncomputable def referenceUV_rightRows {n q : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b : Fin q → Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
  LinearMap.pi fun i => ∑ l, (∑ k, C k l * b i k) • LinearMap.proj l

/-- Wick's formula on arbitrary linear probes of both colour spaces
for a finite Gaussian covariance. The determinant contains the actual
contracted probe entries. Coincidences, singular covariances and
unsupported Fourier components require no extra hypothesis. -/
theorem referenceUV_wick_linearProbes {n q : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : Fin q → Fin n → ℂ) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.ιMulti ℂ q (fun i => referenceUV_colourLinear blackVector (b i)) *
        ExteriorAlgebra.ιMulti ℂ q (fun j => referenceUV_colourLinear whiteVector (w j))) =
      pairNormalization q *
        (Matrix.of fun i j => ∑ k, ∑ l, b i k * C k l * w j l).det := by
  classical
  let Black := (ExteriorAlgebra.ιMulti ℂ q).toMultilinearMap.compLinearMap
    (fun _ => referenceUV_colourLinear (blackVector (n := n)))
  let White := (ExteriorAlgebra.ιMulti ℂ q).toMultilinearMap.compLinearMap
    (fun _ => referenceUV_colourLinear (whiteVector (n := n)))
  let detM := (Matrix.detRowAlternating : (Fin q → ℂ) [⋀^Fin q]→ₗ[ℂ] ℂ).toMultilinearMap
  let detL := fun W => (pairNormalization q) • detM.compLinearMap
    (fun _ => referenceUV_leftRows C W)
  let detR := fun B => (pairNormalization q) • detM.compLinearMap
    (fun _ => referenceUV_rightRows C B)
  have hleft (B W : Fin q → Fin n → ℂ) :
      detL W B = pairNormalization q *
        (Matrix.of fun i j => ∑ k, ∑ l, B i k * C k l * W j l).det := by
    change pairNormalization q * (Matrix.of fun i => referenceUV_leftRows C W (B i)).det = _
    apply congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => pairNormalization q * M.det)
    ext i j
    simp only [referenceUV_leftRows, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.sum_mul, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hright (B W : Fin q → Fin n → ℂ) : detR B W = detL W B := by
    rw [hleft]
    change pairNormalization q * (Matrix.of fun j => referenceUV_rightRows C B (W j)).det = _
    rw [← Matrix.det_transpose (Matrix.of fun i j => ∑ k, ∑ l, B i k * C k l * W j l)]
    apply congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => pairNormalization q * M.det)
    ext j i
    simp only [referenceUV_rightRows, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.sum_mul,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hleftMap (W : Fin q → Fin n → ℂ) :
      ((gaussianCovarianceFunctional C).comp (LinearMap.mulRight ℂ (White W))).compMultilinearMap
        Black = detL W := by
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin n))
    intro bi
    let B := fun i => Pi.basisFun ℂ (Fin n) (bi i)
    have hrightMap : ((gaussianCovarianceFunctional C).comp
        (LinearMap.mulLeft ℂ (Black B))).compMultilinearMap White = detR B := by
      apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ (Fin n))
      intro wi
      let W' := fun j => Pi.basisFun ℂ (Fin n) (wi j)
      change gaussianCovarianceFunctional C (Black B * White W') = detR B W'
      rw [hright, hleft]
      have hB : Black B = ExteriorAlgebra.ιMulti ℂ q (blackVector ∘ bi) := by
        change (ExteriorAlgebra.ιMulti ℂ q) (fun i => referenceUV_colourLinear blackVector (B i)) = _
        exact congrArg (fun v => ExteriorAlgebra.ιMulti ℂ q v)
          (funext fun i => referenceUV_colourLinear_basis _ (bi i))
      have hW : White W' = ExteriorAlgebra.ιMulti ℂ q (whiteVector ∘ wi) := by
        change (ExteriorAlgebra.ιMulti ℂ q) (fun i => referenceUV_colourLinear whiteVector (W' i)) = _
        exact congrArg (fun v => ExteriorAlgebra.ιMulti ℂ q v)
          (funext fun i => referenceUV_colourLinear_basis _ (wi i))
      rw [hB, hW, ← gaussianColourWord, gaussianCovarianceFunctional_colourWord]
      apply congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => pairNormalization q * M.det)
      ext i j
      simp [B, W', Pi.basisFun_apply, Pi.single_apply, ite_mul, mul_ite]
    change gaussianCovarianceFunctional C (Black B * White W) = detL W B
    exact (congrArg (fun F => F W) hrightMap).trans (hright B W)
  exact (congrArg (fun F => F b) (hleftMap w)).trans (hleft b w)

/-- The density product in black-white order has the determinant
without an additional sign: the sorting sign cancels the Wick sign. -/
theorem referenceUV_wick_densityProbes {n q : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : Fin q → Fin n → ℂ) :
    gaussianCovarianceFunctional C (List.ofFn (fun i =>
      ExteriorAlgebra.ι ℂ (referenceUV_colourLinear blackVector (b i)) *
        ExteriorAlgebra.ι ℂ (referenceUV_colourLinear whiteVector (w i)))).prod =
      (Matrix.of fun i j => ∑ k, ∑ l, b i k * C k l * w j l).det := by
  rw [prod_pairs_eq_wedges, map_smul, referenceUV_wick_linearProbes, smul_eq_mul,
    ← mul_assoc, pairNormalization_mul_self, one_mul]

end TiltedIsing.Impl.RG
