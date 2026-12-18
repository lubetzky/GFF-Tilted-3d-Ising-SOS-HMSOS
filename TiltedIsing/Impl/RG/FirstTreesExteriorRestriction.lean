-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOutputRestriction
import Mathlib.Tactic

/-! # Ordered exterior coordinates under window restriction

The order embedding records both colour blocks and their spatial order.
Unlike an equality of coefficient norms, the coordinate identity retains
the complex signs required for a single global effective interaction.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Coordinate restriction along an ordered inclusion of generators. -/
def firstTreeOrderedRestriction {d e : ℕ} (f : Fin (2*d) ↪o Fin (2*e)) :
    GeneratorSpace e →ₗ[ℂ] GeneratorSpace d where
  toFun v := v ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem firstTreeOrderedRestriction_basis {d e : ℕ}
    (f : Fin (2*d) ↪o Fin (2*e)) (j : Fin (2*d)) :
    firstTreeOrderedRestriction f ((Pi.basisFun ℂ (Fin (2*e))) (f j)) =
      (Pi.basisFun ℂ (Fin (2*d))) j := by
  funext i
  simp [firstTreeOrderedRestriction,Pi.basisFun_apply,Pi.single_apply,
    f.injective.eq_iff]

/-- An ordered inclusion creates no extra exterior permutation sign. -/
theorem firstTreeOrderedRestriction_monomial_image {d e : ℕ}
    (f : Fin (2*d) ↪o Fin (2*e)) (U : Finset (Fin (2*d))) :
    ExteriorAlgebra.map (firstTreeOrderedRestriction f)
      (monomialBasis e (U.image f)) = monomialBasis d U := by
  have hcard : (U.image f).card = U.card := Finset.card_image_of_injective _ f.injective
  let u : Fin U.card ↪o Fin (2*d) :=
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard rfl)
  have he : Set.powersetCard.ofFinEmbEquiv (u.trans f) =
      Set.powersetCard.ofCard hcard := by
    apply Subtype.ext
    ext j
    change j ∈ (Set.powersetCard.ofFinEmbEquiv (u.trans f) : Set _) ↔ j ∈ U.image f
    have hm := Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range (u.trans f) j
    change j ∈ (Set.powersetCard.ofFinEmbEquiv (u.trans f) : Set _) ↔
      j ∈ Set.range (u.trans f) at hm
    rw [hm]
    change (∃ i, f (u i) = j) ↔ j ∈ U.image f
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨u i,(Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofCard (rfl : U.card = U.card)) _).mp ⟨i,rfl⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofCard (rfl : U.card = U.card)) i).mpr hi
      exact ⟨j,congrArg f hj⟩
  have he' := congrArg Set.powersetCard.ofFinEmbEquiv.symm he
  simp only [Equiv.symm_apply_apply] at he'
  rw [monomialBasis,ExteriorAlgebra.basis_apply_ofCard _ hcard,
    ExteriorAlgebra.ιMulti_family,← he',ExteriorAlgebra.map_apply_ιMulti]
  rw [monomialBasis,ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card),
    ExteriorAlgebra.ιMulti_family]
  congr 1
  funext i
  exact firstTreeOrderedRestriction_basis f (u i)

/-- A large-window monomial using any excluded generator vanishes on
restriction. This includes all possible collision and degree cases. -/
theorem firstTreeOrderedRestriction_monomial_zero {d e : ℕ}
    (f : Fin (2*d) ↪o Fin (2*e)) (U : Finset (Fin (2*e)))
    (hU : ¬ ↑U ⊆ Set.range f) :
    ExteriorAlgebra.map (firstTreeOrderedRestriction f) (monomialBasis e U) = 0 := by
  obtain ⟨j,hj,hjf⟩ := Set.not_subset.mp hU
  obtain ⟨i,hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
    (Set.powersetCard.ofCard (rfl : U.card = U.card)) j).mpr hj
  rw [monomialBasis,ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card),
    ExteriorAlgebra.ιMulti_family,ExteriorAlgebra.map_apply_ιMulti]
  apply AlternatingMap.map_coord_zero _ i
  change firstTreeOrderedRestriction f ((Pi.basisFun ℂ (Fin (2*e))) _) = 0
  rw [hi]
  funext k
  have hne : f k ≠ j := fun h => hjf ⟨k,h⟩
  simp [firstTreeOrderedRestriction,Pi.basisFun_apply,Pi.single_apply,hne,Ne.symm hne]

/-- Extraction commutes with ordered restriction exactly, including the
empty monomial. The surviving large support is the image support. -/
theorem firstTreeOrderedRestriction_coordinate {d e : ℕ}
    (f : Fin (2*d) ↪o Fin (2*e)) (U : Finset (Fin (2*d))) (X : Algebra e) :
    (monomialBasis d).coord U (ExteriorAlgebra.map (firstTreeOrderedRestriction f) X) =
      (monomialBasis e).coord (U.image f) X := by
  have he : ((monomialBasis d).coord U).comp
      (ExteriorAlgebra.map (firstTreeOrderedRestriction f)).toLinearMap =
        (monomialBasis e).coord (U.image f) := by
    apply (monomialBasis e).ext
    intro V
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    by_cases hV : ↑V ⊆ Set.range f
    · let W := V.preimage f f.injective.injOn
      have hW : W.image f = V := by
        ext j
        simp only [W,Finset.mem_image,Finset.mem_preimage]
        constructor
        · rintro ⟨i,hi,rfl⟩; exact hi
        · intro hj
          obtain ⟨i,rfl⟩ := hV hj
          exact ⟨i,hj,rfl⟩
      rw [← hW,firstTreeOrderedRestriction_monomial_image]
      have hinj : Function.Injective (fun S : Finset (Fin (2*d)) => S.image f) :=
        Finset.image_injective f.injective
      simp [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
        hinj.eq_iff]
    · rw [firstTreeOrderedRestriction_monomial_zero f V hV,map_zero]
      have hne : V ≠ U.image f := by
        intro heq
        apply hV
        rw [heq]
        intro j hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
        exact ⟨i,rfl⟩
      simp [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,hne]
  exact LinearMap.congr_fun he X

/-- The actual source logarithmic summands are compatible on increasing
output windows, with equality of complex ordered coefficients. -/
theorem firstTreeCanonicalSourceSeriesTerm_coordinate_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d e : ℕ} (site : Fin e → ℤ × ℤ) (f : Fin d → Fin e) (hf : StrictMono f)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c (site ∘ f) i) =
    (monomialBasis e).coord (U.image (firstTreeOutputIndex f))
      (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i) := by
  rw [← firstTreeCanonicalSourceSeriesTerm_restrict Q L T D twist ζ radius c site f i]
  exact firstTreeOrderedRestriction_coordinate
    (OrderEmbedding.ofStrictMono (firstTreeOutputIndex f)
      (firstTreeOutputIndex_strictMono f hf)) U _

end TiltedIsing.Impl.RG
