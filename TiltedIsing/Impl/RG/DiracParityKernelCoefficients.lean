-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityQuartic
import Mathlib.Tactic

/-! # Ordered external coefficients of the reflected interaction

Coefficients below are coordinates
in the actual exterior-algebra monomial basis. Reflecting the polynomial
before taking that coordinate preserves the ordering of the external
labels, including the permutation signs produced by their reflection.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Uniform generator scaling acts on a degree-`d` monomial by `c^d`. -/
theorem diracScalarMap_monomial {n : ℕ} (c : ℂ) (s : Finset (Fin (2 * n))) :
    ExteriorAlgebra.map (c • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
      (monomialBasis n s) = c ^ s.card • monomialBasis n s := by
  let w : Fin s.card → GeneratorSpace n :=
    (Pi.basisFun ℂ (Fin (2 * n))) ∘
      Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : s.card = s.card))
  have hmono : monomialBasis n s = ExteriorAlgebra.ιMulti ℂ s.card w := by
    exact ExteriorAlgebra.basis_apply_ofCard _ (rfl : s.card = s.card)
  rw [hmono, ExteriorAlgebra.map_apply_ιMulti]
  change (ExteriorAlgebra.ιMulti ℂ s.card) (fun i => c • w i) = _
  rw [AlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The actual monomial coordinate transforms by the same degree factor,
for arbitrary polynomials, including inhomogeneous connected ones. -/
theorem diracScalarMap_coordinate {n : ℕ} (c : ℂ)
    (s : Finset (Fin (2 * n))) (F : Algebra n) :
    (monomialBasis n).repr
      (ExteriorAlgebra.map (c • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)) F) s =
      c ^ s.card * (monomialBasis n).repr F s := by
  have hh : ((monomialBasis n).coord s).comp
        (ExteriorAlgebra.map (c • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))).toLinearMap =
      (c ^ s.card) • (monomialBasis n).coord s := by
    apply (monomialBasis n).ext
    intro t
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, diracScalarMap_monomial,
      map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst t; rfl
    · simp
  exact LinearMap.congr_fun hh F

/-- Ordered degree-`2m` coordinates of any reflection-invariant polynomial
have source parity `(-1)^m`. Reflection is applied to the actual generators;
no parity is inserted into the coefficient definition. -/
theorem diracParity_ordered_coordinate {n : ℕ} (r : Fin n → Fin n)
    (F : Algebra n)
    (hF : ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r) F = F)
    (m : ℕ) (s : Finset (Fin (2 * n))) (hs : s.card = 2 * m) :
    (monomialBasis n).repr (ExteriorAlgebra.map (gaussianGeneratorMap r r) F) s =
      (-1 : ℂ) ^ m * (monomialBasis n).repr F s := by
  have he : diracScalarGeneratorMap Complex.I r r =
      (Complex.I • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
        (gaussianGeneratorMap r r) := rfl
  have hp : Complex.I ^ s.card = (-1 : ℂ) ^ m := by
    rw [hs, pow_mul, Complex.I_sq]
  have hh := congrArg (fun P : Algebra n => (monomialBasis n).repr P s) hF
  rw [he, ← ExteriorAlgebra.map_comp_map] at hh
  change (monomialBasis n).repr
    (ExteriorAlgebra.map (Complex.I • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
      (ExteriorAlgebra.map (gaussianGeneratorMap r r) F)) s = _ at hh
  rw [diracScalarMap_coordinate, hp] at hh
  rw [← hh, ← mul_assoc, ← mul_pow]
  norm_num

/-- The source finite connected effective interaction has the ordered
`2m`-field kernel parity, at every formal order in the coupling. -/
theorem diracParity_finite_connected_ordered_kernel {n : ℕ} {Site : Type*} [Fintype Site]
    (C : Matrix (Fin n) (Fin n) ℂ) (index : Site → Fin 2 → Fin n)
    (r : Fin n → Fin n) (reflect : Equiv.Perm Site)
    (hindex : ∀ x flavor, r (index x flavor) = index (reflect x) flavor)
    (hodd : ∀ i j, C (r i) (r j) = -C i j) (order m : ℕ)
    (s : Finset (Fin (2 * n))) (hs : s.card = 2 * m) :
    (monomialBasis n).repr (ExteriorAlgebra.map (gaussianGeneratorMap r r)
      (diracConnectedCoefficient C (diracShiftedInteraction index) order)) s =
      (-1 : ℂ) ^ m * (monomialBasis n).repr
        (diracConnectedCoefficient C (diracShiftedInteraction index) order) s :=
  diracParity_ordered_coordinate r _
    (diracParity_finite_connected_quartic C index r reflect hindex hodd order) m s hs

end TiltedIsing.Impl.RG
