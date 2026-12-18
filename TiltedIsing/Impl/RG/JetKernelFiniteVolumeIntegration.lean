-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteTorusPrescribedRG
public import TiltedIsing.Impl.Grassmann.ExpAdd

/-! # Algebraic descent of finite normalized shell integration

Lemma 5.36 [`lem:finite-size-source-kernels`]. The two substitutions
retain the integrated and surviving fields, respectively. The Gaussian
functional is applied after substitution, including at singular shell
covariances. The logarithm is taken at each perturbative order.
-/

public section
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Integrate a finite shell with separate substitutions into its integrated
and surviving fields. -/
@[expose] noncomputable def finiteVolumeShellMoment {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (F : Algebra n) : Algebra d :=
  externalCovarianceFunctional C (ExteriorAlgebra.map (ξ.prod ψ) F)

/-- Restricting to the input modes before the Gaussian step has no effect
when both field substitutions use only those modes. This equality is
algebraic and holds for every exterior polynomial. -/
theorem finiteVolumeShellMoment_restrict {n m d e : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace e)
    (ξ : GeneratorSpace e →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace e →ₗ[ℂ] GeneratorSpace d)
    (F : Algebra n) :
    finiteVolumeShellMoment C (ξ.comp P) (ψ.comp P) F =
      finiteVolumeShellMoment C ξ ψ (ExteriorAlgebra.map P F) := by
  have h : (ξ.comp P).prod (ψ.comp P) = (ξ.prod ψ).comp P := by
    apply LinearMap.ext
    intro v
    rfl
  unfold finiteVolumeShellMoment
  rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- The ordered-partition exponential commutes with finite restriction
of the field generators. -/
theorem finiteTorusMomentOfConnectedSeries_map {n e : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace e)
    (W : ℕ → Algebra n) (r : ℕ) :
    ExteriorAlgebra.map P (finiteTorusMomentOfConnectedSeries W r) =
      finiteTorusMomentOfConnectedSeries (fun i => ExteriorAlgebra.map P (W i)) r := by
  classical
  simp only [finiteTorusMomentOfConnectedSeries, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  split_ifs with h
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def, map_smul]
  · simp

/-- The full connected output of a normalized shell, with the prescribed
rescaling included in the surviving field substitution. -/
@[expose] noncomputable def finiteVolumeShellConnected {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (W : ℕ → Algebra n) (r : ℕ) : Algebra d :=
  diracLogMomentCoefficient (fun i =>
    finiteVolumeShellMoment C ξ ψ (finiteTorusMomentOfConnectedSeries W i)) r

/-- The finite connected integration depends only on the input class,
meaning the exterior coefficients on the modes of the current shell
and of the retained fields. The two representatives are allowed to
live in different presentations of the ambient field space. -/
theorem finiteVolumeShellConnected_eq_of_restriction {n n' m d e : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace e)
    (Q : GeneratorSpace n' →ₗ[ℂ] GeneratorSpace e)
    (ξ : GeneratorSpace e →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace e →ₗ[ℂ] GeneratorSpace d)
    (W : ℕ → Algebra n) (V : ℕ → Algebra n')
    (h : ∀ i, ExteriorAlgebra.map P (W i) = ExteriorAlgebra.map Q (V i))
    (r : ℕ) :
    finiteVolumeShellConnected C (ξ.comp P) (ψ.comp P) W r =
      finiteVolumeShellConnected C (ξ.comp Q) (ψ.comp Q) V r := by
  unfold finiteVolumeShellConnected
  congr 1
  funext i
  rw [finiteVolumeShellMoment_restrict, finiteVolumeShellMoment_restrict,
    finiteTorusMomentOfConnectedSeries_map, finiteTorusMomentOfConnectedSeries_map]
  simp only [h]

/-- The actual normalized finite partition after adding a nilpotent
local correction in the input fields. The retained-field substitution
contains the change of field units. When the vacuum coefficient is
nonzero, the output has vacuum coefficient one. -/
@[expose] noncomputable def finiteVolumeNormalizedPartitionStep {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A Z : Algebra n) : Algebra d :=
  let R := finiteVolumeShellMoment C ξ ψ (Z * IsNilpotent.exp A)
  (grassmannScalarPart d R)⁻¹ • R

/-- Finite normalized integration with an actual exterior exponential
depends only on the restricted input partition and correction. -/
theorem finiteVolumeNormalizedPartitionStep_eq_of_restriction {n n' m d e : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace e)
    (Q : GeneratorSpace n' →ₗ[ℂ] GeneratorSpace e)
    (ξ : GeneratorSpace e →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace e →ₗ[ℂ] GeneratorSpace d)
    {A Z : Algebra n} {B Y : Algebra n'}
    (hA : IsNilpotent A) (hB : IsNilpotent B)
    (hAB : ExteriorAlgebra.map P A = ExteriorAlgebra.map Q B)
    (hZY : ExteriorAlgebra.map P Z = ExteriorAlgebra.map Q Y) :
    finiteVolumeNormalizedPartitionStep C (ξ.comp P) (ψ.comp P) A Z =
      finiteVolumeNormalizedPartitionStep C (ξ.comp Q) (ψ.comp Q) B Y := by
  unfold finiteVolumeNormalizedPartitionStep
  rw [finiteVolumeShellMoment_restrict, finiteVolumeShellMoment_restrict,
    map_mul, map_mul, IsNilpotent.map_exp hA, IsNilpotent.map_exp hB, hAB, hZY]

/-- The finite connected logarithm in the surviving fields. The input
is the normalized partition with constant coefficient one, so the
positive-degree polynomial being logged is nilpotent. -/
@[expose] noncomputable def finiteVolumeConnectedInteraction {n : ℕ}
    (Z : Algebra n) : Algebra n :=
  ∑ r ∈ (Finset.range ((Finset.univ : Finset (Finset (Fin (2 * n)))).card + 1)).erase 0,
    (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) • (Z - 1) ^ r

/-- Successive normalized finite integrations using a prescribed local
correction at each step. An ambient space is used throughout, with the
two field maps defining which modes participate at each step. -/
@[expose] noncomputable def finiteVolumeNormalizedPartitionHistory {n : ℕ}
    (C : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (ξ ψ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (A : ℕ → Algebra n) (Z₀ : Algebra n) : ℕ → Algebra n
  | 0 => Z₀
  | j + 1 =>
    finiteVolumeNormalizedPartitionStep (C j) (ξ j) (ψ j) (A j)
      (finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀ j)

/-- Replacing the prescribed correction by any representative with
identical surviving coefficients gives the same normalized partition
and connected interaction at every finite prefix. -/
theorem finiteVolumeNormalizedPartitionHistory_eq_of_restrictions {n : ℕ}
    (C : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (P ξ ψ : ℕ → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (A B : ℕ → Algebra n) (Z₀ : Algebra n)
    (hA : ∀ j, IsNilpotent (A j)) (hB : ∀ j, IsNilpotent (B j))
    (hAB : ∀ j, ExteriorAlgebra.map (P j) (A j) = ExteriorAlgebra.map (P j) (B j))
    (j : ℕ) :
    finiteVolumeNormalizedPartitionHistory C (fun k => (ξ k).comp (P k))
        (fun k => (ψ k).comp (P k)) A Z₀ j =
      finiteVolumeNormalizedPartitionHistory C (fun k => (ξ k).comp (P k))
        (fun k => (ψ k).comp (P k)) B Z₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [finiteVolumeNormalizedPartitionHistory]
    exact finiteVolumeNormalizedPartitionStep_eq_of_restriction (C j) (P j) (P j)
      (ξ j) (ψ j) (hA j) (hB j) (hAB j) (congrArg (ExteriorAlgebra.map (P j)) ih)

end TiltedIsing.Impl.RG
