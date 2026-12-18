-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearLogAssembly
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearFourier
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # Spatial integration of the signed mixed insertion

The two source chiralities are assigned before Gaussian integration. Integration
commutes with the full connected cumulant, including the vacuum subtraction.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The spatial Fourier vector at a slot, with the independent chiralities of
the two fields at each marked site. -/
@[expose] noncomputable def referenceUV_bilinearFourierField {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (x : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) :
    GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  let s := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i
  referenceUV_positionFieldVector L hL M (referenceUV_bilinearChirality χ s)
    (referenceUV_bareSlotBlack r q i) (x (referenceUV_bareSite s))

private theorem bilinear_slot_substitution {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : ReferenceUVBilinearChiralities q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (x : ReferenceUVBarePositions r q) :
  let V := referenceUV_bilinearFourierField L hL M χ
  let E := fun z i => P (V z i)
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let B := fun i => referenceUV_positionProbe L hL M (referenceUV_bilinearChirality χ (slot i))
    (x (referenceUV_bareSite (slot i)))
  let W := fun i => referenceUV_positionProbe L hL M (referenceUV_bilinearChirality χ (slot i))
    (-x (referenceUV_bareSite (slot i)))
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
    (fun i => (0,E x i))
  let Q : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) × GeneratorSpace d :=
    LinearMap.inl ℂ _ _ + (LinearMap.inr ℂ _ _).comp P
  G ∘ F = Q ∘ V x := by
  dsimp only
  funext i
  cases hblack : referenceUV_bareSlotBlack r q i <;>
      simp only [Function.comp_apply, id_eq, firstTreeOriginalFastVectors,
        Pi.add_apply, hblack, Bool.false_eq_true, ite_false, ite_true, Prod.mk_add_mk, add_zero,
        zero_add, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.add_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.comp_apply,
        firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white,
        referenceUV_bilinearFourierField, referenceUV_positionFieldVector] <;> rfl

/-- The signed selected logarithms are the cumulant of the mixed slot words
under the same generator substitution as the Fourier action. -/
theorem referenceUV_bilinearCumulant_coord_eq_selectedLogs_of_substitution
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (x : ReferenceUVBarePositions r q) :
    let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let V := referenceUV_bilinearFourierField L hL M χ
    let E := fun z i => P (V z i)
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
        (fun i => referenceUV_externalSubstitution P (A.insertion (V x) i))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        (referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j).logDensity L hL M h n x := by
  intro A V E
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let B := fun i => referenceUV_positionProbe L hL M (referenceUV_bilinearChirality χ (slot i))
    (x (referenceUV_bareSite (slot i)))
  let W := fun i => referenceUV_positionProbe L hL M (referenceUV_bilinearChirality χ (slot i))
    (-x (referenceUV_bareSite (slot i)))
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
    (fun i => (0,E x i))
  let Q : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) × GeneratorSpace d :=
    LinearMap.inl ℂ _ _ + (LinearMap.inr ℂ _ _).comp P
  have he : G ∘ F = Q ∘ V x := bilinear_slot_substitution L hL M χ P x
  have hi (i : Fin (r+q)) :
      A.insertion (G ∘ F) i =
        referenceUV_externalSubstitution P (A.insertion (V x) i) := by
    rw [he]
    exact (A.insertion_map_linear Q (V x) i).symm
  have H := referenceUV_bilinearFourierCumulant_coord_eq_selectedLogs L hL v χ M h n u E j x
  change (monomialBasis d).coord u
    (gaussianCovarianceJointCumulant _ (A.insertion (G ∘ F))) = _ at H
  rw [show A.insertion (G ∘ F) =
      (fun i => referenceUV_externalSubstitution P (A.insertion (V x) i)) from funext hi] at H
  exact H

end TiltedIsing.Impl.RG
