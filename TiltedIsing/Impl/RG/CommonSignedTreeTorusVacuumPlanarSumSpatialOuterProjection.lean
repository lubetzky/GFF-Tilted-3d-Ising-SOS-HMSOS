-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterLift
import Mathlib.Tactic

/-! # Projection of the outer polynomial before the correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private theorem vacuumPlanarSpatial_outerSubstitution_outside
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Finset Pt) (p : Fin 2 → ℝ × ℝ) (g : JetLeg × V → M) (x : FieldOccurrence)
    (hx : x ∉ Finset.univ.image (vacuumPlanarSpatial_originalOccurrence V)) :
    vacuumPlanarSpatial_outerSubstitution V p g (Finsupp.single x 1) = 0 := by
  have he : x ∉ Set.range (vacuumPlanarSpatial_originalOccurrence V) := by
    rintro ⟨j,rfl⟩
    exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  unfold vacuumPlanarSpatial_outerSubstitution
  have hb : (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)) x =
      Finsupp.single x 1 := rfl
  rw [← hb, Module.Basis.constr_basis, dite_eq_right he]

/-- Removing the augmentation and lifting on the retained section
reads exactly the nonempty physical supports of that section. -/
theorem vacuumPlanarSpatial_outerSubstitution_positive
    [LinearOrder FieldOccurrence] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : Finset Pt) (p : Fin 2 → ℝ × ℝ) (g : JetLeg × V → M)
    (Y : ExteriorAlgebra ℂ (FieldOccurrence →₀ ℂ)) :
    let occ := vacuumPlanarSpatial_originalOccurrence V
    let P := ExteriorAlgebra.map (vacuumPlanarSpatial_outerSubstitution V p g)
    let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
    P (Y - b.coord ∅ Y • b ∅) =
      ∑ S : Finset (Fin 2 × V), if S.Nonempty then
        b.coord (S.image occ) Y • P (b (S.image occ)) else 0 := by
  classical
  intro occ P b
  let R : Finset FieldOccurrence := Finset.univ.image occ
  let F := P.toLinearMap ∘ₗ (LinearMap.id - (b.coord ∅).smulRight (b ∅))
  let G : ExteriorAlgebra ℂ (FieldOccurrence →₀ ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ M :=
    ∑ S : Finset (Fin 2 × V), if S.Nonempty then
      (b.coord (S.image occ)).smulRight (P (b (S.image occ))) else 0
  let T := vacuumPlanarSpatial_outerSubstitution V p g
  have hT : T.comp (initialEndpoint_supportProjection R) = T := by
    apply (Finsupp.basisSingleOne : Module.Basis FieldOccurrence ℂ (FieldOccurrence →₀ ℂ)).ext
    intro x
    change T (initialEndpoint_supportProjection R (Finsupp.single x 1)) = T (Finsupp.single x 1)
    rw [initialEndpoint_supportProjection_single]
    by_cases hx : x ∈ R
    · simp only [ite_eq_left hx]
    · rw [ite_eq_right hx, map_zero, vacuumPlanarSpatial_outerSubstitution_outside V p g x hx]
  have hout (S : Finset FieldOccurrence) (hS : ¬ S ⊆ R) : P (b S) = 0 := by
    have he := DFunLike.congr_fun (ExteriorAlgebra.map_comp_map (initialEndpoint_supportProjection R) T) (b S)
    rw [hT] at he
    change P (ExteriorAlgebra.map (initialEndpoint_supportProjection R) (b S)) = P (b S) at he
    rw [← he, initialEndpoint_supportProjection_basis, ite_eq_right hS, map_zero]
  have hFG : F = G := by
    apply b.ext
    intro S
    have hF : F (b S) = if S = ∅ then 0 else P (b S) := by
      by_cases hS : S = ∅
      · subst S
        simp [F]
      · simp [F, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
          Ne.symm hS, hS]
    rw [hF]
    have hG (U : Finset (Fin 2 × V)) :
        (if U.Nonempty then
          (b.coord (U.image occ)).smulRight (P (b (U.image occ))) else 0) (b S) =
          if U.Nonempty ∧ U.image occ = S then P (b S) else 0 := by
      by_cases hu : U.Nonempty
      · by_cases he : U.image occ = S
        · simp [hu, he]
        · simp [hu, he, Ne.symm he, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply]
      · simp [hu]
    simp only [G, LinearMap.sum_apply, hG]
    by_cases hS : S ⊆ R
    · let U := S.preimage occ occ.injective.injOn
      have he : U.image occ = S := by
        ext x
        constructor
        · rintro hx
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_preimage.mp hj)
        · intro hx
          obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hS hx)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_preimage.mpr (hj.symm ▸ hx), hj⟩
      rw [Finset.sum_eq_single U]
      · by_cases hu : U.Nonempty
        · have hs : S ≠ ∅ := (he ▸ hu.image occ).ne_empty
          rw [ite_eq_right hs, ite_eq_left ⟨hu, he⟩]
        · have hs : S = ∅ := by
            rw [← he, Finset.not_nonempty_iff_eq_empty.mp hu, Finset.image_empty]
          rw [ite_eq_left hs, ite_eq_right (fun hh => hu hh.1)]
      · intro U' _ hU'
        apply ite_eq_right
        exact fun h => hU' (Finset.image_injective occ.injective (h.2.trans he.symm))
      · simp
    · have hne : S ≠ ∅ := fun h => hS (h ▸ Finset.empty_subset R)
      rw [ite_eq_right hne, hout S hS]
      symm
      apply Finset.sum_eq_zero
      intro U _
      apply ite_eq_right
      rintro ⟨_,rfl⟩
      exact hS (Finset.image_subset_image (Finset.subset_univ _))
  change F Y = _
  rw [hFG]
  unfold G
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> rfl

end TiltedIsing.Impl.RG.Packet3

