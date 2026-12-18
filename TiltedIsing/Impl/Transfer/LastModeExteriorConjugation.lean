-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalReflectedPrefix
import Mathlib.Tactic

/-! # Coefficient conjugation in the ordered exterior algebra -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped ComplexConjugate

section Lift

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

private def ConjugateTarget (M : Type*) [AddCommGroup M] [Module ℂ M] :=
  ExteriorAlgebra ℂ M

private instance conjugateTargetRing : Ring (ConjugateTarget M) :=
  inferInstanceAs (Ring (ExteriorAlgebra ℂ M))

private instance conjugateTargetAlgebra : Algebra ℂ (ConjugateTarget M) :=
  ((algebraMap ℂ (ExteriorAlgebra ℂ M)).comp (starRingEnd ℂ)).toAlgebra'
    (fun z x => Algebra.commutes (conj z) x)

private def conjugateGenerator (c : M →ₛₗ[starRingEnd ℂ] M) : M →ₗ[ℂ] ConjugateTarget M where
  toFun x := ExteriorAlgebra.ι ℂ (c x)
  map_add' x y := by
    change ExteriorAlgebra.ι ℂ (c (x + y)) =
      ExteriorAlgebra.ι ℂ (c x) + ExteriorAlgebra.ι ℂ (c y)
    rw [map_add, map_add]
  map_smul' z x := by
    change ExteriorAlgebra.ι ℂ (c (z • x)) =
      algebraMap ℂ (ExteriorAlgebra ℂ M) (conj z) * ExteriorAlgebra.ι ℂ (c x)
    rw [map_smulₛₗ, map_smul, Algebra.smul_def]

private def conjugateLift (c : M →ₛₗ[starRingEnd ℂ] M) :
    ExteriorAlgebra ℂ M →ₐ[ℂ] ConjugateTarget M :=
  ExteriorAlgebra.lift ℂ ⟨conjugateGenerator c,
    fun x => show ExteriorAlgebra.ι ℂ (c x) * ExteriorAlgebra.ι ℂ (c x) = 0 from
      ExteriorAlgebra.ι_sq_zero (c x)⟩

/-- Lift a conjugate-linear map of generators to the exterior ring.
The complex scalars are conjugated and the order of exterior factors
is preserved. -/
def lastModeExteriorConjugation (c : M →ₛₗ[starRingEnd ℂ] M) :
    ExteriorAlgebra ℂ M →+* ExteriorAlgebra ℂ M :=
  (conjugateLift c).toRingHom

@[simp] theorem lastModeExteriorConjugation_ι (c : M →ₛₗ[starRingEnd ℂ] M) (x : M) :
    lastModeExteriorConjugation c (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (c x) := by
  exact ExteriorAlgebra.lift_ι_apply ℂ (conjugateGenerator c) _ x

@[simp] theorem lastModeExteriorConjugation_scalar (c : M →ₛₗ[starRingEnd ℂ] M) (z : ℂ) :
    lastModeExteriorConjugation c (algebraMap ℂ (ExteriorAlgebra ℂ M) z) =
      algebraMap ℂ (ExteriorAlgebra ℂ M) (conj z) :=
  (conjugateLift c).commutes z

@[simp] theorem lastModeExteriorConjugation_smul (c : M →ₛₗ[starRingEnd ℂ] M)
    (z : ℂ) (X : ExteriorAlgebra ℂ M) :
    lastModeExteriorConjugation c (z • X) = conj z • lastModeExteriorConjugation c X := by
  simp only [Algebra.smul_def, map_mul, lastModeExteriorConjugation_scalar]

/-- Simultaneously conjugating the fields and the substitution commutes
with readout on the entire exterior algebra. -/
theorem lastModeExteriorConjugation_map
    (c : M →ₛₗ[starRingEnd ℂ] M) (d : N →ₛₗ[starRingEnd ℂ] N)
    (f g : M →ₗ[ℂ] N) (hfg : ∀ x, d (f x) = g (c x)) (X : ExteriorAlgebra ℂ M) :
    lastModeExteriorConjugation d (ExteriorAlgebra.map f X) =
      ExteriorAlgebra.map g (lastModeExteriorConjugation c X) := by
  induction X using ExteriorAlgebra.induction with
  | algebraMap z => simp
  | ι x => simp [hfg]
  | mul _ _ hx hy => simp [hx, hy]
  | add _ _ hx hy => simp [hx, hy]

@[simp] theorem lastModeExteriorConjugation_word
    (c : M →ₛₗ[starRingEnd ℂ] M) {k : ℕ} (x : Fin k → M) :
    lastModeExteriorConjugation c (ExteriorAlgebra.ιMulti ℂ k x) =
      ExteriorAlgebra.ιMulti ℂ k (c ∘ x) := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti]
  | succ k ih =>
    simp only [ExteriorAlgebra.ιMulti_succ_apply, map_mul, lastModeExteriorConjugation_ι, ih]
    rfl

end Lift

end TiltedIsing.Impl.Transfer
