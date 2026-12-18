-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointCoordinates
import Mathlib.Tactic

/-! # Signed physical coefficients under support projection

Projection deletes generators outside a physical window.
It preserves the complex coordinate of every support inside that window.
This lets arbitrary window reindexings be compared in one exterior basis.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- Delete precisely the physical generators outside S. -/
@[expose] noncomputable def initialEndpoint_supportProjection (S : Finset FieldOccurrence) :
    (FieldOccurrence →₀ ℂ) →ₗ[ℂ] (FieldOccurrence →₀ ℂ) :=
  (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)).constr ℂ
    (fun x => if x ∈ S then Finsupp.single x 1 else 0)

theorem initialEndpoint_supportProjection_single (S : Finset FieldOccurrence)
    (x : FieldOccurrence) :
    initialEndpoint_supportProjection S (Finsupp.single x 1) =
      if x ∈ S then Finsupp.single x 1 else 0 := by
  exact Module.Basis.constr_basis _ _ _ x

/-- Projection acts on each support monomial, retaining its exact sign. -/
theorem initialEndpoint_supportProjection_basis (S U : Finset FieldOccurrence) :
    ExteriorAlgebra.map (initialEndpoint_supportProjection S) (initialEndpoint_exteriorBasis U) =
      if U ⊆ S then initialEndpoint_exteriorBasis U else 0 := by
  rw [initialEndpoint_exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _
    (rfl : U.card = U.card), ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.map_apply_ιMulti]
  let v :=
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : U.card = U.card))
  change ExteriorAlgebra.ιMulti ℂ U.card
    (fun i => initialEndpoint_supportProjection S (Finsupp.single (v i) 1)) = _
  by_cases h : U ⊆ S
  · rw [if_pos h]
    have he (i : Fin U.card) : v i ∈ S := h
      ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofCard (rfl : U.card = U.card)) _).mp ⟨i,rfl⟩)
    simp_rw [initialEndpoint_supportProjection_single, if_pos (he _)]
    rfl
  · rw [if_neg h]
    obtain ⟨x,hx,hxs⟩ := Finset.not_subset.mp h
    obtain ⟨i,hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (rfl : U.card = U.card)) x).mpr hx
    apply AlternatingMap.map_coord_zero _ i
    change initialEndpoint_supportProjection S (Finsupp.single (v i) 1) = 0
    rw [hi, initialEndpoint_supportProjection_single, if_neg hxs]

/-- Every coordinate inside the retained window is exactly unchanged. -/
theorem initialEndpoint_supportProjection_coordinate (S U : Finset FieldOccurrence)
    (hU : U ⊆ S) (z : ExteriorAlgebra ℂ (FieldOccurrence →₀ ℂ)) :
    initialEndpoint_exteriorBasis.repr
      (ExteriorAlgebra.map (initialEndpoint_supportProjection S) z) U =
      initialEndpoint_exteriorBasis.repr z U := by
  have he : (initialEndpoint_exteriorBasis.coord U).comp
      (ExteriorAlgebra.map (initialEndpoint_supportProjection S)).toLinearMap =
      initialEndpoint_exteriorBasis.coord U := by
    apply initialEndpoint_exteriorBasis.ext
    intro V
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      initialEndpoint_supportProjection_basis]
    by_cases hV : V ⊆ S
    · simp [hV]
    · have hne : V ≠ U := fun h => hV (h ▸ hU)
      simp [hV, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, hne, Ne.symm hne]
  exact LinearMap.congr_fun he z

/-- Extracting a physical finite-window coordinate includes the actual
permutation sign of the finite word. -/
theorem initialEndpoint_windowInteraction_coordinate
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (z : Algebra n)
    (U : Finset (Fin (2*n))) :
    initialEndpoint_exteriorBasis.repr
      (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n) z)
      (U.image (firstTreeWindowOutput sites n)) =
      (monomialBasis n).repr z U *
        initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U) := by
  change (initialEndpoint_exteriorBasis.coord
    (U.image (firstTreeWindowOutput sites n))) _ = _
  rw [initialEndpoint_windowInteraction, map_sum]
  have hinj := Finset.image_injective (firstTreeWindowOutput_injective sites n)
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, hinj.eq_iff]
  simp

end TiltedIsing.Impl.RG
