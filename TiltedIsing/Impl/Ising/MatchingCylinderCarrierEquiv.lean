-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingSectorFillingBridge
public import TiltedIsing.Impl.Ising.MatchingCylinderBudgets
import Mathlib.Tactic

/-! # Identification of the two infinite-cylinder contour carriers

See the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Finite-support fillings and connected zero-end
plaquette supports determine each other, including the filling and mass.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge MatchingCylinder
noncomputable section
open scoped Classical

/-- A finite-support filling vanishes outside a bounded height slab. -/
theorem matchingCylinder_zeroEnd (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour (M.lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    IsZeroEndFilling (contourSectorHeight n Θ₁ Θ₂ M)
      γ.boundary_finite.toFinset γ.filling := by
  constructor
  · obtain ⟨H,hH⟩ := (γ.filling_finite.image
      (fun q => |contourSectorHeight n Θ₁ Θ₂ M q|)).bddAbove
    refine ⟨H, fun q hq => ?_⟩
    cases hf : γ.filling q
    · rfl
    · exact False.elim (not_le_of_gt hq (hH ⟨q,hf,rfl⟩))
  · intro b
    change _ ↔ project (contourSectorLattice n Θ₁ Θ₂ M) b ∈ γ.boundary_finite.toFinset
    exact (show _ ↔ project (contourSectorLattice n Θ₁ Θ₂ M) b ∈
      matchingCylinderBoundary _ γ.filling by
        simp only [matchingCylinderBoundary,Set.mem_setOf_eq,project,QuotientAddGroup.mk_add]
        rfl).trans
      (γ.boundary_finite.mem_toFinset).symm

/-- Reverse transfer: an contour determines its exact plaquette support. -/
def matchingCylinderSupportContour (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour (M.lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    MatchingSectorContour n Θ₁ Θ₂ M :=
  ⟨γ.boundary_finite.toFinset, by
    refine ⟨?_,?_,γ.filling,matchingCylinder_zeroEnd n Θ₁ Θ₂ M γ⟩
    · exact γ.boundary_finite.toFinset_nonempty.mpr γ.boundary_nonempty
    · change ((matchingCylinderPlaquetteGraph _).induce
        (↑γ.boundary_finite.toFinset : Set (MatchingCylinderPlaquette
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))))).Connected
      rw [γ.boundary_finite.coe_toFinset]
      exact γ.boundary_connected⟩

/-- Reverse transfer preserves the filling, by zero-end uniqueness. -/
theorem matchingCylinderSupportContour_filling (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour (M.lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    filling (matchingCylinderSupportContour n Θ₁ Θ₂ M γ) = γ.filling :=
  matchingSectorFilling_unique n Θ₁ Θ₂ M _ _ _
    (filling_spec _) (matchingCylinder_zeroEnd n Θ₁ Θ₂ M γ)

/-- Mass is preserved, so activity and all mass-weighted path factors agree. -/
theorem matchingCylinderSupportContour_mass (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour (M.lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    mass (matchingCylinderSupportContour n Θ₁ Θ₂ M γ) = matchingCylinderContourSize γ := by
  exact (Set.ncard_eq_toFinset_card _ γ.boundary_finite).symm

/-- Exact identification with the carrier of the filling and ancestor budgets.
No contour, filling or internal multiplicity is discarded (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def matchingCylinderContourEquiv (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    MatchingSectorContour n Θ₁ Θ₂ M ≃
      MatchingCylinderContour (M.lift_of_injective
        (quotientNeighbor_injective_positive n Θ₁ Θ₂)) where
  toFun := matchingSectorGeometricContour n Θ₁ Θ₂ M
  invFun := matchingCylinderSupportContour n Θ₁ Θ₂ M
  left_inv γ := by
    apply Subtype.ext
    apply Finset.coe_injective
    change (↑((matchingSectorGeometricContour n Θ₁ Θ₂ M γ).boundary_finite.toFinset) :
      Set (MatchingCylinderPlaquette (M.lift_of_injective
        (quotientNeighbor_injective_positive n Θ₁ Θ₂)))) = _
    rw [(matchingSectorGeometricContour n Θ₁ Θ₂ M γ).boundary_finite.coe_toFinset]
    exact matchingSector_boundary_eq n Θ₁ Θ₂ M γ
  right_inv γ := by
    have hext : ∀ (a b : MatchingCylinderContour (M.lift_of_injective
        (quotientNeighbor_injective_positive n Θ₁ Θ₂))), a.filling = b.filling → a = b := by
      intro a b h
      cases a
      cases b
      cases h
      rfl
    apply hext
    exact matchingCylinderSupportContour_filling n Θ₁ Θ₂ M γ

/-- The exact carrier identification preserves the source incompatibility relation. -/
theorem matchingCylinderSupportContour_incompatible (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ δ : MatchingCylinderContour (M.lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    Incompatible (matchingCylinderSupportContour n Θ₁ Θ₂ M γ)
      (matchingCylinderSupportContour n Θ₁ Θ₂ M δ) ↔
      matchingCylinderContoursIncompatible γ δ := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    exact ⟨p,γ.boundary_finite.mem_toFinset.mp hp,q,δ.boundary_finite.mem_toFinset.mp hq,h⟩
  · rintro ⟨p,hp,q,hq,h⟩
    exact ⟨p,γ.boundary_finite.mem_toFinset.mpr hp,q,δ.boundary_finite.mem_toFinset.mpr hq,h⟩

/-- Boltzmann activities agree on the two carriers. -/
theorem matchingCylinderSupportContour_activity (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (β : ℝ)
    (γ : MatchingCylinderContour (M.lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    activity β (matchingCylinderSupportContour n Θ₁ Θ₂ M γ) =
      matchingCylinderContourActivity β γ := by
  unfold activity matchingCylinderContourActivity
  rw [matchingCylinderSupportContour_mass]

end
end TiltedIsing.Impl.Ising
end
