-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeWickExterior
import Mathlib.Algebra.Ring.ULift
import Mathlib.Tactic

/-! # Conjugated changes of Grassmann generators

Appendix B (B.1) and (B.4) conjugate the coefficients before changing
the generators. The resulting map is conjugate-linear and multiplicative.
The Wick identity uses the same change of coefficients on the pairing. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

noncomputable local instance conjugateTargetAlgebra {P : Type*} [AddCommGroup P] [Module ℂ P] :
    Algebra ℂ (ULift.{0} (ExteriorAlgebra ℂ P)) :=
  let e : ULift.{0} (ExteriorAlgebra ℂ P) ≃+* ExteriorAlgebra ℂ P := ULift.ringEquiv
  (e.symm.toRingHom.comp
    ((algebraMap ℂ (ExteriorAlgebra ℂ P)).comp (starRingEnd ℂ))).toAlgebra' (fun c x =>
      ULift.ext (Algebra.commutes (star c) x.down))

private noncomputable def conjugateAlgHom (f : M →ₛₗ[starRingEnd ℂ] N) :
    ExteriorAlgebra ℂ M →ₐ[ℂ] ULift.{0} (ExteriorAlgebra ℂ N) := by
  let A := ULift.{0} (ExteriorAlgebra ℂ N)
  letI targetModule : Module ℂ A := (conjugateTargetAlgebra (P := N)).toModule
  let g : M →ₗ[ℂ] A :=
    { toFun := fun x => ⟨ExteriorAlgebra.ι ℂ (f x)⟩
      map_add' := fun x y => ULift.ext (by
        change ExteriorAlgebra.ι ℂ (f (x + y)) =
          ExteriorAlgebra.ι ℂ (f x) + ExteriorAlgebra.ι ℂ (f y)
        rw [map_add, map_add])
      map_smul' := fun c x => ULift.ext (by
        change ExteriorAlgebra.ι ℂ (f (c • x)) =
          algebraMap ℂ (ExteriorAlgebra ℂ N) (star c) * ExteriorAlgebra.ι ℂ (f x)
        rw [map_smulₛₗ, map_smul, Algebra.smul_def]
        rfl) }
  exact ExteriorAlgebra.lift ℂ ⟨g, fun x => ULift.ext (ExteriorAlgebra.ι_sq_zero (f x))⟩

/-- The exterior extension of a conjugate-linear change of generators. -/
noncomputable def conjugateExterior (f : M →ₛₗ[starRingEnd ℂ] N) :
    ExteriorAlgebra ℂ M →+* ExteriorAlgebra ℂ N :=
  ULift.ringEquiv.toRingHom.comp (conjugateAlgHom f).toRingHom

theorem conjugateExterior_ι (f : M →ₛₗ[starRingEnd ℂ] N) (x : M) :
    conjugateExterior f (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (f x) := by
  change ((conjugateAlgHom f) (ExteriorAlgebra.ι ℂ x)).down = _
  unfold conjugateAlgHom
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

theorem conjugateExterior_ιMulti (f : M →ₛₗ[starRingEnd ℂ] N) {k : ℕ}
    (u : Fin k → M) :
    conjugateExterior f (ExteriorAlgebra.ιMulti ℂ k u) =
      ExteriorAlgebra.ιMulti ℂ k (f ∘ u) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, conjugateExterior_ι]

theorem conjugateExterior_algebraMap (f : M →ₛₗ[starRingEnd ℂ] N) (c : ℂ) :
    conjugateExterior f (algebraMap ℂ _ c) = algebraMap ℂ _ (star c) := by
  exact congrArg ULift.down ((conjugateAlgHom f).commutes c)

theorem conjugateExterior_smul (f : M →ₛₗ[starRingEnd ℂ] N) (c : ℂ)
    (U : ExteriorAlgebra ℂ M) :
    conjugateExterior f (c • U) = star c • conjugateExterior f U := by
  simp only [Algebra.smul_def, map_mul, conjugateExterior_algebraMap]

private theorem conjugateExterior_contractLeft
    (f : M →ₛₗ[starRingEnd ℂ] N) (b : Module.Dual ℂ M) (d : Module.Dual ℂ N)
    (hd : ∀ x, d (f x) = star (b x)) (U : ExteriorAlgebra ℂ M) :
    conjugateExterior f (CliffordAlgebra.contractLeft b U) =
      CliffordAlgebra.contractLeft d (conjugateExterior f U) := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, conjugateExterior_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap]
  | add U V hU hV => simp only [map_add, hU, hV]
  | ι_mul U x hU =>
    change conjugateExterior f (CliffordAlgebra.contractLeft b (ExteriorAlgebra.ι ℂ x * U)) =
      CliffordAlgebra.contractLeft d (conjugateExterior f (ExteriorAlgebra.ι ℂ x * U))
    rw [map_mul (conjugateExterior f), conjugateExterior_ι]
    rw [show ExteriorAlgebra.ι ℂ x = CliffordAlgebra.ι (0 : QuadraticForm ℂ M) x from rfl,
      show ExteriorAlgebra.ι ℂ (f x) = CliffordAlgebra.ι (0 : QuadraticForm ℂ N) (f x) from rfl,
      CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul,
      map_sub, conjugateExterior_smul, map_mul]
    change star (b x) • conjugateExterior f U -
      conjugateExterior f (ExteriorAlgebra.ι ℂ x) *
        conjugateExterior f (CliffordAlgebra.contractLeft b U) =
      d (f x) • conjugateExterior f U -
        ExteriorAlgebra.ι ℂ (f x) * CliffordAlgebra.contractLeft d (conjugateExterior f U)
    rw [conjugateExterior_ι, hd, hU]

private theorem exteriorWick_algebraMap (B : LinearMap.BilinForm ℂ M)
    (hB : ∀ x, B x x = 0) (c : ℂ) :
    exteriorWick B hB (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, exteriorWick_one]

/-- The Wick map is equivariant under the two anti-linear symmetries of
Appendix B when the transformed pairing has conjugated coefficients. -/
theorem exteriorWick_conjugate_of_pairing (f : M →ₛₗ[starRingEnd ℂ] N)
    (B : LinearMap.BilinForm ℂ M) (D : LinearMap.BilinForm ℂ N)
    (hB : ∀ x, B x x = 0) (hD : ∀ y, D y y = 0)
    (hf : ∀ x y, D (f x) (f y) = star (B x y)) (U : ExteriorAlgebra ℂ M) :
    exteriorWick D hD (conjugateExterior f U) =
      conjugateExterior f (exteriorWick B hB U) := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [conjugateExterior_algebraMap, exteriorWick_algebraMap]
  | add U V hU hV => simp only [map_add, hU, hV]
  | ι_mul U x hU =>
    change exteriorWick D hD (conjugateExterior f (ExteriorAlgebra.ι ℂ x * U)) = _
    simp only [map_mul, conjugateExterior_ι, exteriorWick_ι_mul, map_add, hU]
    rw [conjugateExterior_contractLeft f (B x) (D (f x)) (hf x)]

end TiltedIsing.Impl.Reference.GMT17Native
