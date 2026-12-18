-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIntegratedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
import Mathlib.Tactic

/-! # Bare Grassmann words in the common Fourier carrier

Keeping the actual source order and the two density sites of every
coupling vertex identifies the slotwise insertion used by the
contraction expansion with the insertion used by the formal log.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The Fourier field vector associated to a bare slot, including its
actual colour, chirality, and site. -/
@[expose] noncomputable def referenceUV_bareFourierField {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) :
    GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  let s := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i
  referenceUV_positionFieldVector L hL M (referenceUV_bareChirality χ s)
    (referenceUV_bareSlotBlack r q i) (x (referenceUV_bareSite s))

/-- With surviving probes supplied by the common linear substitution,
the two-component generator map at every slot is exactly
the generator substitution used in the formal Gaussian integral. -/
theorem referenceUV_bareFourier_slot_substitution
    {r q d : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
    let B := fun i => referenceUV_positionProbe L hL M (referenceUV_bareChirality χ (slot i))
      (x (referenceUV_bareSite (slot i)))
    let W := fun i => referenceUV_positionProbe L hL M (referenceUV_bareChirality χ (slot i))
      (-x (referenceUV_bareSite (slot i)))
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let V := referenceUV_bareFourierField L hL M χ x
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,P (V i)))
    G ∘ F = fun i => (V i, P (V i)) := by
  dsimp only
  funext i
  cases hblack : referenceUV_bareSlotBlack r q i <;>
    simp only [Function.comp_apply, id_eq, firstTreeOriginalFastVectors, Pi.add_apply, hblack,
      Bool.false_eq_true, if_false, if_true, Prod.mk_add_mk, add_zero, zero_add,
      LinearMap.prodMap_apply, LinearMap.id_apply, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, referenceUV_bareFourierField,
      referenceUV_positionFieldVector]

/-- Substitution of the surviving fields can be moved outside the
ordered product at each bare vertex. -/
theorem referenceUV_bareFourier_insertion_map {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (i : Fin (r+q)) :
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let V := referenceUV_bareFourierField L hL M χ x
    a.insertion (fun j => (V j, P (V j))) i =
      referenceUV_externalSubstitution P (a.insertion V i) := by
  dsimp only
  let Q := LinearMap.inl ℂ _ _ + (LinearMap.inr ℂ _ _).comp P
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let V := referenceUV_bareFourierField L hL M χ x
  have hcomp : Q ∘ V = (fun j => (V j, P (V j))) := by
    funext j
    simp [Q]
  change a.insertion (fun j => (V j, P (V j))) i = ExteriorAlgebra.map Q (a.insertion V i)
  rw [← hcomp]
  exact (a.insertion_map_linear Q V i).symm

/-- The integrated cumulant's readout uses the same slot substitution
as the common-carrier formal logarithm. -/
theorem referenceUV_bareFourierCumulantCoord_of_substitution {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool) (h : ℤ) (n : ℕ)
    (x : ReferenceUVBarePositions r q) (u : Finset (Fin (2*d)))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let V := referenceUV_bareFourierField L hL M χ x
    referenceUV_bareFourierCumulantCoord L hL χ M h n u
      (fun z j => P (referenceUV_bareFourierField L hL M χ z j)) x =
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
          (fun i => referenceUV_externalSubstitution P (a.insertion V i))) := by
  dsimp only
  dsimp only [referenceUV_bareFourierCumulantCoord]

  rw [referenceUV_bareFourier_slot_substitution L hL M χ x P]
  apply congrArg ((monomialBasis d).coord u)
  apply congrArg (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M))
  funext i
  exact referenceUV_bareFourier_insertion_map L hL M χ x P i

private theorem barePositionDensity_eq_fields (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω : Bool) (z : ℝ × ℝ) :
    referenceUV_positionDensity L hL M ω z =
      ExteriorAlgebra.ι ℂ (referenceUV_positionFieldVector L hL M ω true z) *
      ExteriorAlgebra.ι ℂ (referenceUV_positionFieldVector L hL M ω false z) := by
  simp [referenceUV_positionDensity, referenceUV_positionFieldVector, referenceUV_colourLinear,
    Module.Basis.constr_apply_fintype]

private theorem bareWord_ofFn_cast {k n : ℕ} (h : k = n) {A : Type*} (F : Fin k → A) :
    List.ofFn F = List.ofFn (fun j : Fin n => F (Fin.cast h.symm j)) := by
  subst n
  rfl

/-- Each coupling vertex is the product of its two densities, with the
negative chirality at the first site and the positive at the second. -/
theorem referenceUV_bareFourier_coupling_insertion
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q) (i : Fin r) :
    (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
      (referenceUV_bareFourierField L hL M χ x) (Fin.castAdd q i) =
        referenceUV_positionDensity L hL M false (x (referenceUV_barePair i 0)) *
        referenceUV_positionDensity L hL M true (x (referenceUV_barePair i 1)) := by
  have hi : (Fin.castAdd q i).val < r := i.isLt
  have hdeg : referenceUV_bareDegree r q (Fin.castAdd q i) = 4 := ite_eq_left hi
  let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  have hfield (j : Fin 4) :
      referenceUV_bareFourierField L hL M χ x (e ⟨Fin.castAdd q i, Fin.cast hdeg.symm j⟩) =
        referenceUV_positionFieldVector L hL M (decide (2 ≤ j.val))
          (decide (j.val % 2 = 0))
          (x (referenceUV_barePair i ⟨j.val/2, by omega⟩)) := by
    let z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) :=
      ⟨Fin.castAdd q i, Fin.cast hdeg.symm j⟩
    change referenceUV_positionFieldVector L hL M
      (referenceUV_bareChirality χ (e.symm (e z)))
      (decide ((e.symm (e z)).2.val % 2 = 0))
      (x (referenceUV_bareSite (e.symm (e z)))) = _
    rw [e.symm_apply_apply]
    simp only [z, referenceUV_bareChirality, referenceUV_bareSite, hi, dite_true,
      Fin.val_cast]
    rfl
  simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
    jetKernelOneStepInputWords, List.map_ofFn, Function.comp_def]
  change (List.ofFn (fun j : Fin (referenceUV_bareDegree r q (Fin.castAdd q i)) =>
    ExteriorAlgebra.ι ℂ (referenceUV_bareFourierField L hL M χ x (e ⟨Fin.castAdd q i,j⟩)))).prod = _
  rw [bareWord_ofFn_cast hdeg]
  simp only [hfield, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    barePositionDensity_eq_fields]
  norm_num [Fin.succ, referenceUV_barePair, mul_assoc]

/-- Each source vertex is the single density at its actual source
position and with the chirality of that source slot. -/
theorem referenceUV_bareFourier_source_insertion
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q) (i : Fin q) :
    (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
      (referenceUV_bareFourierField L hL M χ x) (Fin.natAdd r i) =
        referenceUV_positionDensity L hL M (χ i) (x (referenceUV_bareSource i)) := by
  have hi : ¬ (Fin.natAdd r i).val < r := by simp
  have hdeg : referenceUV_bareDegree r q (Fin.natAdd r i) = 2 := ite_eq_right hi
  let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  have hfield (j : Fin 2) :
      referenceUV_bareFourierField L hL M χ x (e ⟨Fin.natAdd r i, Fin.cast hdeg.symm j⟩) =
        referenceUV_positionFieldVector L hL M (χ i) (decide (j.val % 2 = 0))
          (x (referenceUV_bareSource i)) := by
    let z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q) :=
      ⟨Fin.natAdd r i, Fin.cast hdeg.symm j⟩
    change referenceUV_positionFieldVector L hL M
      (referenceUV_bareChirality χ (e.symm (e z)))
      (decide ((e.symm (e z)).2.val % 2 = 0))
      (x (referenceUV_bareSite (e.symm (e z)))) = _
    rw [e.symm_apply_apply]
    have hx : (⟨r+(r+i.val), by omega⟩ : Fin (2*r+q)) = referenceUV_bareSource i := by
      apply Fin.ext
      simp [referenceUV_bareSource, two_mul, Nat.add_assoc]
    simp [z, referenceUV_bareChirality, referenceUV_bareSite, hx]
  simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
    jetKernelOneStepInputWords, List.map_ofFn, Function.comp_def]
  change (List.ofFn (fun j : Fin (referenceUV_bareDegree r q (Fin.natAdd r i)) =>
    ExteriorAlgebra.ι ℂ (referenceUV_bareFourierField L hL M χ x (e ⟨Fin.natAdd r i,j⟩)))).prod = _
  rw [bareWord_ofFn_cast hdeg]
  simp only [hfield, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    barePositionDensity_eq_fields]
  norm_num [Fin.succ]

end TiltedIsing.Impl.RG
