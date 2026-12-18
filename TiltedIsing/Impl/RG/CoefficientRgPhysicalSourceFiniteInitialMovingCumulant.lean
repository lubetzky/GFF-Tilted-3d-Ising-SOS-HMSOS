-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationTermContinuity
import all TiltedIsing.Impl.RG.MovingFirstIntegrationTermContinuity
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Continuity of signed ultraviolet words in both sets of rows

At a fixed tuple the torus fast covariance and the external fields can
vary simultaneously. We use the actual Berezin and exterior products
before taking local limits (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private noncomputable def movingGaussExternalBasis (n d : ℕ) :
    Module.Basis (Finset (Fin (2 * n) ⊕ Fin (2 * d))) ℂ (GaussianExternalAlgebra n d) := by
  letI : LinearOrder (Fin (2 * n) ⊕ Fin (2 * d)) :=
    LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  exact ((Pi.basisFun ℂ (Fin (2 * n))).prod (Pi.basisFun ℂ (Fin (2 * d)))).ExteriorAlgebra

private theorem movingGaussExteriorWord_coord_continuous
    {Y : Type*} [TopologicalSpace Y] {I : Type*} {n d : ℕ}
    (f : I → Y → GeneratorSpace n × GeneratorSpace d)
    (hfast : ∀ i j, Continuous fun y => (f i y).1 j)
    (hext : ∀ i j, Continuous fun y => (f i y).2 j)
    (w : List I) (K : Finset (Fin (2 * n) ⊕ Fin (2 * d))) :
    Continuous fun y => (movingGaussExternalBasis n d).repr
      ((w.map fun i => ExteriorAlgebra.ι ℂ (f i y)).prod) K := by
  apply coordinates_list_prod_continuous
  intro i J
  let b := (Pi.basisFun ℂ (Fin (2 * n))).prod (Pi.basisFun ℂ (Fin (2 * d)))
  let L : (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] ℂ :=
    ((movingGaussExternalBasis n d).coord J).comp (ExteriorAlgebra.ι ℂ)
  have h (y : Y) :
      (movingGaussExternalBasis n d).repr (ExteriorAlgebra.ι ℂ (f i y)) J =
        ∑ j, (b.repr (f i y) j) * L (b j) := by
    change L (f i y) = _
    conv_lhs => rw [← b.sum_repr (f i y)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [h]
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ continuous_const
  cases j with
  | inl j => simpa [b] using hfast i j
  | inr j => simpa [b] using hext i j

/-- The signed cumulant of literal ordered words is jointly continuous
in the fast covariance, both parts of each field vector and the vertex
coefficients. No invertibility hypothesis on the covariance is needed. -/
theorem gaussianCovarianceJointCumulant_orderedWords_coordinate_continuous
    {Y V I : Type*} [TopologicalSpace Y] [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Y → Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j, Continuous fun y => C y i j)
    (f : V → I → Y → GeneratorSpace n × GeneratorSpace d)
    (hfast : ∀ v i j, Continuous fun y => (f v i y).1 j)
    (hext : ∀ v i j, Continuous fun y => (f v i y).2 j)
    (w : V → List I) (a : V → Y → ℂ) (ha : ∀ v, Continuous (a v))
    (U : Finset (Fin (2 * d))) :
    Continuous fun y => (monomialBasis d).coord U (gaussianCovarianceJointCumulant (C y)
      (fun v => a v y • (((w v).map fun i => ExteriorAlgebra.ι ℂ (f v i y)).prod))) := by
  let b := movingGaussExternalBasis n d
  let X (v : V) (y : Y) : GaussianExternalAlgebra n d :=
    a v y • (((w v).map fun i => ExteriorAlgebra.ι ℂ (f v i y)).prod)
  have hX (v : V) (J : Finset (Fin (2 * n) ⊕ Fin (2 * d))) :
      Continuous fun y => b.repr (X v y) J := by
    simp only [b, X, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact continuous_mul.comp ((ha v).prodMk
      (movingGaussExteriorWord_coord_continuous (f v) (hfast v) (hext v) (w v) J))
  have h (y : Y) :
      gaussianCovarianceJointCumulant (C y) (fun v => X v y) =
        ∑ J : V → Finset (Fin (2 * n) ⊕ Fin (2 * d)),
          (∏ v, b.repr (X v y) (J v)) •
            gaussianCovarianceJointCumulant (C y) (fun v => b (J v)) := by
    simp only [← firstSourceCumulantMultilinear_gaussian]
    let M := firstSourceCumulantMultilinear (V := V) (externalCovarianceFunctional (d := d) (C y))
    change M (fun v => X v y) =
      ∑ J : V → Finset (Fin (2 * n) ⊕ Fin (2 * d)),
        (∏ v, b.repr (X v y) (J v)) • M (fun v => b (J v))
    have he : (fun v => X v y) = fun v => ∑ J, b.repr (X v y) J • b J :=
      funext fun v => (b.sum_repr (X v y)).symm
    conv_lhs => rw [he]
    rw [M.map_sum]
    simp only [M.map_smul_univ]
  change Continuous fun y => (monomialBasis d).coord U
    (gaussianCovarianceJointCumulant (C y) (fun v => X v y))
  simp_rw [h, map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun J _ =>
    (continuous_finsetProd _ fun v _ => hX v (J v)).mul
      (gaussianCovarianceJointCumulant_coordinate_continuous C hC (fun v => b (J v)) U)

end TiltedIsing.Impl.RG
