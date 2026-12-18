-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityBerezinChange
import Mathlib.Tactic

/-! # Per-monomial exterior transformation

The algebraic identity in §5.3 [`sec:first-integration`] is a change of the black linear
forms in one exterior product. It requires no disjointness from any other
monomial, and does not assert a simultaneous global substitution.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- A top alternating form with arbitrary target is its value on a basis
times the determinant of the input coordinates. -/
theorem fatExterior_alternating_eq_det_smul {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (F : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] M) :
    F = (Pi.basisFun ℂ (Fin n)).det.smulRight (F (Pi.basisFun ℂ (Fin n))) := by
  apply Module.Basis.ext_alternating (Pi.basisFun ℂ (Fin n))
  intro i hi
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  change F ((Pi.basisFun ℂ (Fin n)) ∘ σ) =
    ((Pi.basisFun ℂ (Fin n)).det ((Pi.basisFun ℂ (Fin n)) ∘ σ)) • F (Pi.basisFun ℂ (Fin n))
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self]
  simp

/-- Exterior products of the matrix-transformed black forms gain exactly
`det K`. The vector family may contain repetitions; no independence or
non-overlap hypothesis is required for this identity. -/
theorem fatExterior_matrix_identity {n N : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → GeneratorSpace N) :
    ExteriorAlgebra.ιMulti ℂ n (fun i => ∑ j, K j i • b j) =
      K.det • ExteriorAlgebra.ιMulti ℂ n b := by
  let f : (Fin n → ℂ) →ₗ[ℂ] GeneratorSpace N := (Pi.basisFun ℂ (Fin n)).constr ℂ b
  let F := (ExteriorAlgebra.ιMulti ℂ n).compLinearMap f
  have h := congrArg (fun G : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] Algebra N => G (fun i j => K j i))
    (fatExterior_alternating_eq_det_smul F)
  have hf (i : Fin n) : f (fun j => K j i) = ∑ j, K j i • b j := by
    simp [f, Module.Basis.constr_apply, Finsupp.linearCombination_apply, Matrix.transpose_apply]
  have hb : f ∘ (Pi.basisFun ℂ (Fin n)) = b := by
    funext i
    exact Module.Basis.constr_basis _ _ _ i
  change ExteriorAlgebra.ιMulti ℂ n (fun i => f (fun j => K j i)) =
    (Pi.basisFun ℂ (Fin n)).det (fun i j => K j i) •
      ExteriorAlgebra.ιMulti ℂ n (f ∘ (Pi.basisFun ℂ (Fin n))) at h
  have hd : (Pi.basisFun ℂ (Fin n)).det (fun i j => K j i) = K.det := by
    have hm : (Pi.basisFun ℂ (Fin n)).toMatrix (fun i j => K j i) = K := by
      ext i j
      change (Pi.basisFun ℂ (Fin n)).repr (fun k => K k j) i = K i j
      simp
    rw [Module.Basis.det_apply, hm]
  rw [hd, hb] at h
  simp_rw [hf] at h
  exact h

/-- The weighted source identity, with the determinant's nonvanishing
required only by the displayed division. It holds inside the
actual exterior algebra even when different source monomials overlap. -/
theorem firstIntegrationFat_exterior_identity {n N : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (b w : Fin n → GeneratorSpace N) (weight : ℂ) :
    weight • (ExteriorAlgebra.ιMulti ℂ n b * ExteriorAlgebra.ιMulti ℂ n w) =
      (weight / K.det) •
        (ExteriorAlgebra.ιMulti ℂ n (fun i => ∑ j, K j i • b j) *
          ExteriorAlgebra.ιMulti ℂ n w) := by
  rw [fatExterior_matrix_identity, smul_mul_assoc, smul_smul, div_mul_cancel₀ _ hK]

end TiltedIsing.Impl.RG
