-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointCoordinates
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm

/-! # Exterior signs of collision-free BBF output assignments -/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Grassmann

private noncomputable def imageExteriorWord {m d : ℕ} (v : Fin m → Fin (2 * d)) :
    Algebra d := ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (v i) 1)

private theorem imageExteriorWord_perm {m d : ℕ} (v : Fin m → Fin (2 * d))
    (σ : Equiv.Perm (Fin m)) :
    imageExteriorWord (v ∘ σ) = (σ.sign : ℂ) • imageExteriorWord v := by
  unfold imageExteriorWord
  change ExteriorAlgebra.ιMulti ℂ m
    ((fun i => (Pi.single (v i) 1 : GeneratorSpace d)) ∘ σ) = _
  rw [AlternatingMap.map_perm]
  simp only [Units.smul_def, Int.cast_smul_eq_zsmul]

/-- The ordered row and the assigned external word together contribute
the sign of the assignment permutation on a collision-free row. This
formula is independent of the ambient ordering of the generators. -/
theorem torusFirstStep_imageOrderedExteriorSign {m d : ℕ}
    (v : Fin m → Fin (2 * d)) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin m)) :
    let U := Finset.univ.image v
    (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (v i) 1)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ m
        (fun i => Pi.single (v (σ i)) 1)) = (σ.sign : ℂ) := by
  intro U
  change (monomialBasis d).coord U (imageExteriorWord v) *
    (monomialBasis d).coord U (imageExteriorWord (v ∘ σ)) = _
  have hcard : U.card = m := by
    change (Finset.univ.image v).card = m
    rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
  let π : Equiv.Perm (Fin m) :=
    (Finset.orderIsoOfFin U hcard).toEquiv.trans
      ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
  have hword : imageExteriorWord (v ∘ π) = monomialBasis d U := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ hcard,
      ExteriorAlgebra.ιMulti_family]
    unfold imageExteriorWord
    apply congrArg (fun w : Fin m → GeneratorSpace d => ExteriorAlgebra.ιMulti ℂ m w)
    funext j
    simp [π, Equiv.apply_ofInjective_symm, Pi.basisFun_apply] <;> rfl
  let a := (monomialBasis d).coord U (imageExteriorWord v)
  have hsign : (π.sign : ℂ) * a = 1 := by
    have h := congrArg ((monomialBasis d).coord U) ((imageExteriorWord_perm v π).symm.trans hword)
    simpa [a, smul_eq_mul] using h
  have hsquare : a * a = 1 := by
    rcases Int.units_eq_one_or π.sign with hp | hp
    · have ha : a = 1 := by simpa [hp] using hsign
      simp [ha]
    · have ha : a = -1 := by simpa [hp] using congrArg Neg.neg hsign
      simp [ha]
  rw [imageExteriorWord_perm v σ, map_smul, smul_eq_mul]
  change a * ((σ.sign : ℂ) * a) = _
  rw [mul_left_comm, hsquare, mul_one]

/-- In the bulk BBF row the physical ordering sign and the window's
support sign give exactly the same ordered sign as the row of window
generators. Thus moving to the physical occurrence order introduces no
additional phase in a collision-free BBF summand. -/
theorem torusFirstStep_bulkImage_windowOrdering [LinearOrder FieldOccurrence]
    {m d : ℕ} (sites : ℕ ≃ Lozenge.HexCoord) (v : Fin m → Fin (2 * d)) :
    let U := Finset.univ.image v
    initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ v) =
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ m (fun i => Pi.single (v i) 1)) *
        initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U) := by
  intro U
  have hmap : ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)
      (imageExteriorWord v) = initialEndpoint_word (firstTreeWindowOutput sites d ∘ v) := by
    rw [imageExteriorWord, ExteriorAlgebra.map_apply_ιMulti, initialEndpoint_word]
    apply congrArg (fun w : Fin m → (FieldOccurrence →₀ ℂ) => ExteriorAlgebra.ιMulti ℂ m w)
    funext i
    change initialEndpoint_windowGeneratorMap sites d (Pi.single (v i) 1) =
      Finsupp.single (firstTreeWindowOutput sites d (v i)) 1
    rw [← Pi.basisFun_apply]
    exact Module.Basis.constr_basis _ _ _ _
  have he := initialEndpoint_windowInteraction_coordinate sites d (imageExteriorWord v) U
  have hU : U.image (firstTreeWindowOutput sites d) =
      @Finset.image _ _ LinearOrder.toDecidableEq (firstTreeWindowOutput sites d ∘ v)
        Finset.univ := by
    ext z
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨v i, ⟨i, rfl⟩, rfl⟩
  rw [hmap, hU] at he
  simpa only [initialEndpoint_orderingSign, Module.Basis.coord_apply, imageExteriorWord] using he

/-- The two exterior order corrections in the bulk BBF formula give
the assignment sign appearing in the torus formula. -/
theorem torusFirstStep_bulkImage_windowOrderedExteriorSign [LinearOrder FieldOccurrence]
    {m d : ℕ} (sites : ℕ ≃ Lozenge.HexCoord) (v : Fin m → Fin (2 * d))
    (hv : Function.Injective v) (σ : Equiv.Perm (Fin m)) :
    let U := Finset.univ.image v
    initialEndpoint_orderingSign (firstTreeWindowOutput sites d ∘ v) *
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ m
        (fun i => Pi.single (v (σ i)) 1)) = (σ.sign : ℂ) := by
  intro U
  have hinj : Function.Injective (initialEndpoint_windowTuple sites d U) :=
    (firstTreeWindowOutput_injective sites d).comp (U.orderEmbOfFin rfl).injective
  obtain ⟨π, hπ⟩ := initialEndpoint_orderingSign_isSign _ hinj
  have hs : initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U) *
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U) = 1 := by
    rw [hπ]
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  rw [torusFirstStep_bulkImage_windowOrdering sites v, mul_assoc _ _
    (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U)), hs, mul_one]
  exact torusFirstStep_imageOrderedExteriorSign v hv σ

end TiltedIsing.Impl.RG
