-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductProjection
import Mathlib.Tactic

/-! # The contributing exterior pieces in the scalar and quadratic products -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A monomial coordinate reads exactly the component of its degree. -/
theorem referenceUV_exteriorComponent_coord {d : ℕ} (A : Algebra d)
    (f : ℕ) (s : Finset (Fin (2*d))) :
    (monomialBasis d).coord s (referenceUV_exteriorComponent f A) =
      if s.card = f then (monomialBasis d).coord s A else 0 := by
  classical
  let C := monomialBasis d
  let g (i : Finset (Fin (2*d))) := C.coord i A • C i
  have h : referenceUV_exteriorComponent f A =
      ∑ i : Finset (Fin (2*d)), if i.card = f then g i else 0 := by
    change (∑ i : {i : Finset (Fin (2*d)) // i.card = f}, g i.val) = _
    rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  rw [h, map_sum, Finset.sum_eq_single s]
  · by_cases hs : s.card = f <;> simp [hs, g, C]
  · intro i _ hi
    by_cases hf : i.card = f <;> simp [hf, g, C, hi, Ne.symm hi]
  · intro hh
    exact (hh (Finset.mem_univ s)).elim

private theorem coord_mul_basis_expansion {d : ℕ} (u : Finset (Fin (2*d)))
    (A B : Algebra d) :
    let C := monomialBasis d
    C.coord u (A*B) =
      ∑ s, ∑ t, C.coord u (C s*C t) * (C.coord s A * C.coord t B) := by
  intro C
  conv_lhs => rw [← C.sum_repr A, ← C.sum_repr B]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Module.Basis.coord_apply]
  ring

/-- The scalar part of a product uses exactly the two scalar pieces. -/
theorem referenceUV_scalarCoord_mul_eq_scalarComponents {d : ℕ} (A B : Algebra d) :
    (monomialBasis d).coord ∅ (A*B) =
      (monomialBasis d).coord ∅ (referenceUV_exteriorComponent 0 A * referenceUV_exteriorComponent 0 B) := by
  rw [coord_mul_basis_expansion, coord_mul_basis_expansion]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [referenceUV_exteriorComponent_coord]
  by_cases hs : s.card = 0 <;> by_cases ht : t.card = 0
  · simp only [hs, ht, ite_true]
  all_goals
    have hm : (monomialBasis d) s * (monomialBasis d) t ∈ ⋀[ℂ]^(s.card+t.card) (GeneratorSpace d) :=
      SetLike.GradedMul.mul_mem (monomialBasis_mem_exteriorPower s) (monomialBasis_mem_exteriorPower t)
    have hz : (monomialBasis d).coord ∅ ((monomialBasis d) s * (monomialBasis d) t) = 0 :=
      monomialBasis_repr_eq_zero_of_mem_exteriorPower _ hm ∅ (by simp only [Finset.card_empty]; omega)
    simp only [hz, zero_mul]

/-- The quadratic component of an even product pairs one scalar
piece with one quadratic piece, in either order of the factors. -/
theorem referenceUV_quadraticCoord_mul_eq_scalarQuadraticComponents
    {d : ℕ} (A B : Algebra d) (hA : GrassmannEven A)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    (monomialBasis d).coord u (A*B) =
      (monomialBasis d).coord u (referenceUV_exteriorComponent 0 A * referenceUV_exteriorComponent 2 B) +
      (monomialBasis d).coord u (referenceUV_exteriorComponent 2 A * referenceUV_exteriorComponent 0 B) := by
  rw [coord_mul_basis_expansion, coord_mul_basis_expansion, coord_mul_basis_expansion,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [referenceUV_exteriorComponent_coord]
  by_cases h₁ : s.card = 0 ∧ t.card = 2
  · simp [h₁.1, h₁.2]
  by_cases h₂ : s.card = 2 ∧ t.card = 0
  · simp [h₂.1, h₂.2]
  have hz : (monomialBasis d).coord u ((monomialBasis d) s * (monomialBasis d) t) *
      ((monomialBasis d).coord s A * (monomialBasis d).coord t B) = 0 := by
    by_cases hs : s.card+t.card = 2
    · have hc : s.card = 1 := by omega
      have hodd : ¬ Even s.card := by rw [hc]; decide
      have hzero : (monomialBasis d).coord s A = 0 := hA s hodd
      rw [hzero, zero_mul, mul_zero]
    · have hm : (monomialBasis d) s * (monomialBasis d) t ∈ ⋀[ℂ]^(s.card+t.card) (GeneratorSpace d) :=
        SetLike.GradedMul.mul_mem (monomialBasis_mem_exteriorPower s) (monomialBasis_mem_exteriorPower t)
      have hzero : (monomialBasis d).coord u ((monomialBasis d) s * (monomialBasis d) t) = 0 :=
        monomialBasis_repr_eq_zero_of_mem_exteriorPower _ hm u (by omega)
      rw [hzero, zero_mul]
  rw [hz]
  rcases not_and_or.mp h₁ with h₁' | h₁' <;> rcases not_and_or.mp h₂ with h₂' | h₂' <;>
    simp [h₁', h₂']

end TiltedIsing.Impl.RG
