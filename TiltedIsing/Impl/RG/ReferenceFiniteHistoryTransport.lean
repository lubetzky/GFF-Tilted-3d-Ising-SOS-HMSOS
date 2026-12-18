-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParitySuccessiveMoments
import Mathlib.Tactic

/-! # All finite perturbative orders under successive covariance pullbacks -/

public section
open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A field map intertwines the full finite Gaussian step when it pulls
back the Gaussian functional. The same field map acts on the remaining
external generators. The domain and codomain mode counts may differ. -/
theorem referenceGaussianIntegration_map_of_pullback {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (t : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ht : ∀ F, gaussianCovarianceFunctional D (ExteriorAlgebra.map t F) =
      gaussianCovarianceFunctional C F) (F : Algebra n) :
    diracGaussianIntegration D (ExteriorAlgebra.map t F) =
      ExteriorAlgebra.map t (diracGaussianIntegration C F) := by
  have hm : (diracFieldDiagonal m).comp t = (t.prodMap t).comp (diracFieldDiagonal n) := by
    ext v <;> simp [diracFieldDiagonal]
  simp only [diracGaussianIntegration, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hm,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  have h : (externalCovarianceFunctional D).comp
      (ExteriorAlgebra.map (t.prodMap t)).toLinearMap =
        (ExteriorAlgebra.map t).toLinearMap.comp (externalCovarianceFunctional C) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n n)
    rintro _ ⟨r, s, k, b, w, e, _, _, rfl⟩
    have hinl (P : Algebra n) :
        ExteriorAlgebra.map (t.prodMap t)
          (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n)) P) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace m))
          (ExteriorAlgebra.map t P) := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map]
      congr 1
      ext v <;> simp
    have hinr (P : Algebra n) :
        ExteriorAlgebra.map (t.prodMap t)
          (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)) P) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
          (ExteriorAlgebra.map t P) := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map]
      congr 1
      ext v <;> simp
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul,
      hinl, hinr, externalCovarianceFunctional_separated, map_smul, ht]
  exact LinearMap.congr_fun h _

/-- Equality of finite shells at the Gaussian level transports every
successive moment along a list of matched shells. -/
theorem referenceSuccessiveMoment_map_of_pullbacks {n m : ℕ}
    (Cs : List (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ))
    (t : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ht : ∀ c ∈ Cs, ∀ F, gaussianCovarianceFunctional c.2 (ExteriorAlgebra.map t F) =
      gaussianCovarianceFunctional c.1 F) (V : Algebra n) (k : ℕ) :
    diracSuccessiveMoment (Cs.map Prod.snd) (ExteriorAlgebra.map t V) k =
      ExteriorAlgebra.map t (diracSuccessiveMoment (Cs.map Prod.fst) V k) := by
  induction Cs with
  | nil => exact (map_pow (ExteriorAlgebra.map t) V k).symm
  | cons c Cs ih =>
    simp only [List.map_cons, diracSuccessiveMoment]
    rw [ih (fun c hc => ht c (List.mem_cons_of_mem _ hc))]
    exact referenceGaussianIntegration_map_of_pullback c.1 c.2 t (ht c (by simp)) _

/-- The logarithm preserves coefficientwise transport, with the
ordered-partition signs and factorials kept in the coefficient. -/
theorem referenceLogMomentCoefficient_map {n m : ℕ}
    (M : ℕ → Algebra n) (t : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (order : ℕ) :
    diracLogMomentCoefficient (fun k => ExteriorAlgebra.map t (M k)) order =
      ExteriorAlgebra.map t (diracLogMomentCoefficient M order) := by
  simp only [diracLogMomentCoefficient, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def]
  · simp

/-- Finite all-order consequence on connected coefficients. Equalities
are before localization, degree or momentum cutoffs are removed. -/
theorem referenceSuccessiveConnectedCoefficient_map_of_pullbacks {n m : ℕ}
    (Cs : List (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin m) (Fin m) ℂ))
    (t : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ht : ∀ c ∈ Cs, ∀ F, gaussianCovarianceFunctional c.2 (ExteriorAlgebra.map t F) =
      gaussianCovarianceFunctional c.1 F) (V : Algebra n) (k : ℕ) :
    diracSuccessiveConnectedCoefficient (Cs.map Prod.snd) (ExteriorAlgebra.map t V) k =
      ExteriorAlgebra.map t (diracSuccessiveConnectedCoefficient (Cs.map Prod.fst) V k) := by
  unfold diracSuccessiveConnectedCoefficient
  rw [show diracSuccessiveMoment (Cs.map Prod.snd) (ExteriorAlgebra.map t V) =
    (fun k => ExteriorAlgebra.map t (diracSuccessiveMoment (Cs.map Prod.fst) V k)) from
      funext (referenceSuccessiveMoment_map_of_pullbacks Cs t ht V)]
  exact referenceLogMomentCoefficient_map _ t k

end TiltedIsing.Impl.RG
