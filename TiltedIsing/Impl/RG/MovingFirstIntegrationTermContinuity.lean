-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Continuity of fixed terms of the moving first integration

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Each fixed tuple of input patterns contributes a
continuous function of the actual moving covariance. The original slow
external profile is common to the family.
-/

public section
open Classical
open scoped BigOperators TensorProduct
namespace TiltedIsing.Impl.RG
open Grassmann Dimers

private theorem covarianceFunctional_continuous
    {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (C : Y → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, Continuous fun y => C y i j) (F : Algebra n) :
    Continuous fun y => gaussianCovarianceFunctional (C y) F := by
  have hF : F ∈ Submodule.span ℂ (gaussianColourWords n) := by
    rw [gaussianColourWords_span]
    exact Submodule.mem_top
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨r,s,b,w⟩,rfl⟩ := h
    by_cases hrs : r = s
    · subst s
      simp only [gaussianCovarianceFunctional_colourWord]
      exact continuous_const.mul ((continuous_pi fun i => continuous_pi fun j =>
        hC (b i) (w j)).matrix_det)
    · simp only [gaussianCovarianceFunctional_unbalanced _ _ _ hrs]
      exact continuous_const
  | zero => simp only [map_zero]; exact continuous_const
  | add _ _ _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | smul c _ _ h =>
    simp only [map_smul, smul_eq_mul]
    exact continuous_const.mul h

private theorem externalCovarianceFunctional_coordinate_continuous
    {Y : Type*} [TopologicalSpace Y] {n d : ℕ}
    (C : Y → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, Continuous fun y => C y i j)
    (L : Algebra d →ₗ[ℂ] ℂ) (F : GaussianExternalAlgebra n d) :
    Continuous fun y => L (externalCovarianceFunctional (C y) F) := by
  let E := GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace n))
    (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace d))
  let e := E.symm.toLinearMap.comp
    (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace n) (GeneratorSpace d)).toLinearMap
  change Continuous fun y => L ((TensorProduct.lid ℂ (Algebra d))
    (TensorProduct.map (gaussianCovarianceFunctional (C y)) LinearMap.id (e F)))
  generalize e F = Z
  induction Z using TensorProduct.inductionOn with
  | tmul f a =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      map_smul, smul_eq_mul]
    exact (covarianceFunctional_continuous C hC f).mul continuous_const
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂

private theorem coordinates_mul_continuous
    {Y B I : Type*} [TopologicalSpace Y] [Fintype I] [Ring B] [Algebra ℂ B]
    (b : Module.Basis I ℂ B) {f g : Y → B}
    (hf : ∀ i, Continuous fun y => b.repr (f y) i)
    (hg : ∀ i, Continuous fun y => b.repr (g y) i) (i : I) :
    Continuous fun y => b.repr (f y * g y) i := by
  simp_rw [← b.coord_apply] at hf hg ⊢
  have he (y : Y) : b.coord i (f y * g y) =
      ∑ j, ∑ k, b.coord j (f y) * b.coord k (g y) * b.coord i (b j * b k) := by
    conv_lhs =>
      rw [← b.sum_repr (f y), ← b.sum_repr (g y)]
    simp only [← b.coord_apply, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [he]
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    ((hf j).mul (hg k)).mul continuous_const

private theorem coordinates_list_prod_continuous
    {Y B I J : Type*} [TopologicalSpace Y] [Fintype I] [Ring B] [Algebra ℂ B]
    (b : Module.Basis I ℂ B) (f : J → Y → B)
    (h : ∀ j i, Continuous fun y => b.repr (f j y) i) (l : List J) (i : I) :
    Continuous fun y => b.repr ((l.map fun j => f j y).prod) i := by
  induction l generalizing i with
  | nil =>
    change Continuous (fun _ : Y => b.repr (1 : B) i)
    exact continuous_const
  | cons j l ih =>
    exact coordinates_mul_continuous b (h j) ih i

/-- A fixed finite Gaussian cumulant coefficient is continuous in the
covariance, including where the covariance is singular. -/
theorem gaussianCovarianceJointCumulant_coordinate_continuous
    {Y V : Type*} [TopologicalSpace Y] [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Y → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, Continuous fun y => C y i j)
    (X : V → GaussianExternalAlgebra n d) (U : Finset (Fin (2*d))) :
    Continuous fun y => (monomialBasis d).coord U (gaussianCovarianceJointCumulant (C y) X) := by
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp only [map_sum, map_smul, smul_eq_mul]
  refine continuous_finsetSum _ fun r _ => continuous_const.mul
    (continuous_finsetSum _ fun f _ => ?_)
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true]
    let moment (j : Fin r) (y : Y) := gaussianJointMoment (windowGaussianKernel (C y).transpose)
      (windowGaussianKernel_det_ne_zero (C y).transpose)
      (fun i => gaussianOccurrenceLift (X i)) (Finset.univ.filter fun i => f i = j)
    have hmoment j i : Continuous (fun y => (monomialBasis d).repr (moment j y) i) := by
      simp only [moment, ← Module.Basis.coord_apply, gaussianOccurrenceLift_jointMoment]
      exact externalCovarianceFunctional_coordinate_continuous C hC _ _
    simpa only [List.map_ofFn, Function.comp_def, id_eq, ← Module.Basis.coord_apply, moment] using
      coordinates_list_prod_continuous (monomialBasis d) moment hmoment (List.ofFn id) U
  · simp only [hf, ite_false, map_zero]
    exact continuous_const

/-- With a common external multiplier, each literal paired-field summand
is continuous in the moving parameter at every fixed output position. -/
theorem firstStepFamilyCanonicalSourceSeriesTerm_continuous
    {ι : Type*} {Ξ : Type} [TopologicalSpace ι] [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y₀ : ι)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    Continuous fun y =>
      (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) := by
  have he (y x) : D.externalKernel y x = D.externalKernel y₀ x := by
    rw [D.external_fourier, D.external_fourier, hext y]
  unfold firstStepFamilyCanonicalSourceSeriesTerm firstStepFamilyCanonicalSourceCumulant
  simp only [map_smul, smul_eq_mul]
  apply continuous_const.mul
  let S := fun v => (firstTreeCanonicalInputData L T (i.2 v)).2.2
  have hE (y : ι) : firstStepFamilyPatchOriginalExternal S D y c site =
      firstStepFamilyPatchOriginalExternal S D y₀ c site := by
    funext j
    simp only [firstStepFamilyPatchOriginalExternal, he]
  let input (y : ι) (v : Fin (i.1 + 1)) :=
    firstTreeCanonicalInputCoefficient Q D.weights twist (i.2 v) •
      ((firstTreeCanonicalSourceWord L T (i.2 v)).map (fun x =>
        ExteriorAlgebra.ι ℂ (firstTreePatchFullVector
          (firstStepFamilyPatchOriginalExternal S D y c site) (⟨v,x.1⟩,x.2)))).prod
  change Continuous fun y => (monomialBasis d).coord U
    (gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D y) (input y))
  have hi (y : ι) : input y = input y₀ := by
    unfold input
    rw [hE y]
  simp_rw [hi]
  exact gaussianCovarianceJointCumulant_coordinate_continuous _
    (fun a b => hfast _) _ _

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `gaussianCovarianceJointCumulant_coordinate_continuous`

```lean
theorem gaussianCovarianceJointCumulant_coordinate_continuous
    {Y V : Type*} [TopologicalSpace Y] [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Y → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, Continuous fun y => C y i j)
    (X : V → GaussianExternalAlgebra n d) (U : Finset (Fin (2*d))) :
    Continuous fun y => (monomialBasis d).coord U (gaussianCovarianceJointCumulant (C y) X)
```

The fixed tuple of insertions is `X`. The moving covariance entries are continuous by `hC`. The result concerns one finite cumulant coefficient at `U`.

### `firstStepFamilyCanonicalSourceSeriesTerm_continuous`

```lean
theorem firstStepFamilyCanonicalSourceSeriesTerm_continuous
    {ι : Type*} {Ξ : Type} [TopologicalSpace ι] [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y₀ : ι)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    Continuous fun y =>
      (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i)
```

The moving covariance has continuous entries by `hfast`, and `hext` identifies the common slow profile. The result is the source summand at the fixed input tuple `i` and the output monomial `U`.
-/
