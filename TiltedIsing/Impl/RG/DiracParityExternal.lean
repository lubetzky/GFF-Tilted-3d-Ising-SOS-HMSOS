-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityGaussian
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Reflection with external Grassmann fields retained

The actual Gaussian integration intertwines simultaneous reflection of
the integrated and external fields with reflection of the external
result.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Simultaneous scalar relabeling of integrated and external generators.
-/
@[expose] noncomputable def diracJointGeneratorMap {n d : ℕ}
    (c : ℂ) (r : Fin n → Fin n) (t : Fin d → Fin d) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace n × GeneratorSpace d) :=
  (diracScalarGeneratorMap c r r).prodMap (diracScalarGeneratorMap c t t)

/-- Naturality of joint exterior substitution on the integrated summand. -/
theorem diracJointGeneratorMap_inl {n d : ℕ}
    (c : ℂ) (r : Fin n → Fin n) (t : Fin d → Fin d) (F : Algebra n) :
    ExteriorAlgebra.map (diracJointGeneratorMap c r t)
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
    ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
      (ExteriorAlgebra.map (diracScalarGeneratorMap c r r) F) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hh : (diracJointGeneratorMap c r t).comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)).comp (diracScalarGeneratorMap c r r) := by
    apply LinearMap.ext
    intro v
    simp [diracJointGeneratorMap]
  rw [hh]

/-- Naturality on the external summand. -/
theorem diracJointGeneratorMap_inr {n d : ℕ}
    (c : ℂ) (r : Fin n → Fin n) (t : Fin d → Fin d) (F : Algebra d) :
    ExteriorAlgebra.map (diracJointGeneratorMap c r t)
      (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
    ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
      (ExteriorAlgebra.map (diracScalarGeneratorMap c t t) F) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hh : (diracJointGeneratorMap c r t).comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp (diracScalarGeneratorMap c t t) := by
    apply LinearMap.ext
    intro v
    simp [diracJointGeneratorMap]
  rw [hh]

/-- The actual coefficient-valued Berezin functional intertwines all
covariance-preserving scalar relabelings, including at singular covariance.
-/
theorem externalCovarianceFunctional_scalar_relabel {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (r : Fin n → Fin n) (t : Fin d → Fin d)
    (hC : ∀ i j, c ^ 2 * C (r i) (r j) = C i j) :
    (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map (diracJointGeneratorMap c r t)).toLinearMap =
    (ExteriorAlgebra.map (diracScalarGeneratorMap c t t)).toLinearMap.comp
      (externalCovarianceFunctional C) := by
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨u, v, w, b, h, e, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [gaussianExternalWord, map_mul, diracJointGeneratorMap_inl, diracJointGeneratorMap_inr,
    externalCovarianceFunctional_separated, externalCovarianceFunctional_separated, map_smul]
  have heq := LinearMap.congr_fun (gaussianCovarianceFunctional_scalar_relabel C c r r hC)
    (gaussianColourWord b h)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at heq
  rw [heq]

/-- Source oddness makes simultaneous reflection a symmetry also before
extracting any external coefficient. -/
theorem diracParity_external_reflection {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → Fin n) (t : Fin d → Fin d)
    (hodd : ∀ i j, C (r i) (r j) = -C i j)
    (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C (ExteriorAlgebra.map (diracJointGeneratorMap Complex.I r t) F) =
      ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I t t)
        (externalCovarianceFunctional C F) := by
  apply LinearMap.congr_fun (externalCovarianceFunctional_scalar_relabel C Complex.I r t ?_) F
  intro i j
  rw [Complex.I_sq, hodd]
  ring

end TiltedIsing.Impl.RG
