-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesLinearCovariance
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import Mathlib.Tactic

/-! # The actual fat column transformation with external coefficients

Theorem 5.10 [`thm:truncated_expectation_bound`]. The selected-matrix change of the
integrated fields pulls back the actual Gaussian covariance, while
external generators and their prescribed order are retained.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Actual colour-linear column transformation, fixing every external
field generator. -/
noncomputable def firstTreeColumnExternalMap {n m d : ℕ}
    (b : Fin n → Fin m) (Q : Fin n → Fin m → ℂ) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace m × GeneratorSpace d) :=
  (firstTreeColumnGeneratorMap b Q).prodMap LinearMap.id

private theorem map_inl {n m d : ℕ} (b : Fin n → Fin m)
    (Q : Fin n → Fin m → ℂ) (F : Algebra n) :
    ExteriorAlgebra.map (firstTreeColumnExternalMap (d := d) b Q)
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d))
        (ExteriorAlgebra.map (firstTreeColumnGeneratorMap b Q) F) := by
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
  rfl

private theorem map_inr {n m d : ℕ} (b : Fin n → Fin m)
    (Q : Fin n → Fin m → ℂ) (F : Algebra d) :
    ExteriorAlgebra.map (firstTreeColumnExternalMap (d := d) b Q)
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d)) F := by
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
  have heq : (firstTreeColumnExternalMap (d := d) b Q).comp
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d) := by
    apply LinearMap.ext
    intro v
    simp [firstTreeColumnExternalMap]
  rw [heq]

/-- Linear-combination covariance naturality for the full actual
coefficient-valued normalized Berezin functional. -/
theorem firstTreeColumnExternalFunctional_naturality {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b : Fin n → Fin m)
    (Q : Fin n → Fin m → ℂ) :
    (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map (firstTreeColumnExternalMap b Q)).toLinearMap =
      externalCovarianceFunctional (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k)) := by
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨r,s,t,u,v,e,_,_,rfl⟩
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  rw [gaussianExternalWord,map_mul,map_inl,map_inr,
    externalCovarianceFunctional_separated,externalCovarianceFunctional_separated]
  congr 1
  exact firstTreeColumnFunctional_word C b Q u v

/-- Actual connected coefficients are preserved by the fat linear
change when its actual pulled-back covariance is used. This equality
precedes every external coefficient extraction and every absolute bound. -/
theorem firstTreeColumnCumulant_naturality {n m d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ) (b : Fin n → Fin m)
    (Q : Fin n → Fin m → ℂ) (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (firstTreeColumnExternalMap b Q) (X i)) =
      gaussianCovarianceJointCumulant (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k)) X := by
  have hm (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.map (firstTreeColumnExternalMap b Q) (X i))).prod =
      externalCovarianceFunctional (Matrix.of (fun i j => ∑ k, Q j k*C (b i) k))
        ((S.sort (· ≤ ·)).map X).prod := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map (ExteriorAlgebra.map (firstTreeColumnExternalMap b Q) ∘ X)).prod = _
    rw [← List.map_map,← map_list_prod]
    exact LinearMap.congr_fun (firstTreeColumnExternalFunctional_naturality C b Q) _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment,hm]

end TiltedIsing.Impl.RG
