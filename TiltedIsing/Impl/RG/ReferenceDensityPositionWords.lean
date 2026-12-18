-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityPositionComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusIntegratedReadout
import Mathlib.Tactic

/-! # Scalar bare words in the spatial readout -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The complete spatial bare words in the readout use the finite density
field at each site. On interaction vertices the first slot pair is
negative-chiral and the second is positive-chiral. -/
@[expose] noncomputable def referenceDensitySpatialBareWord
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ)
    (χ : Fin m → Bool) (x : ReferenceUVBarePositions r m) (i : Fin (r+m)) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  if hi : i.val < r then
    referenceDensityTorusDensity L hL N false (x (referenceUV_barePair ⟨i.val, hi⟩ 0)) *
      referenceDensityTorusDensity L hL N true (x (referenceUV_barePair ⟨i.val, hi⟩ 1))
  else referenceDensityTorusDensity L hL N
    (χ ⟨i.val-r, by have := i.isLt; omega⟩)
    (x (referenceUV_bareSource ⟨i.val-r, by have := i.isLt; omega⟩))

/-- On the all-contracted coefficient, the actual probed insertion
is the exterior embedding of the complete finite density word. -/
theorem referenceDensitySpatialBareWord_eq_insertion
    {r m d : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ)
    (χ : Fin m → Bool) (x : ReferenceUVBarePositions r m) (i : Fin (r+m)) :
    let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r m)).symm
    let B := fun j => referenceUV_positionProbe L hL N (referenceUV_bareChirality χ (slot j))
      (x (referenceUV_bareSite (slot j)))
    let W := fun j => referenceUV_positionProbe L hL N (referenceUV_bareChirality χ (slot j))
      (-x (referenceUV_bareSite (slot j)))
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r m)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r m) id id
    a.insertion (G ∘ F) i =
      ExteriorAlgebra.map (LinearMap.inl ℂ _ (GeneratorSpace d))
        (referenceDensitySpatialBareWord L hL N χ x i) := by
  intro slot B W G a F
  let e := jetKernelOneStepInputEnum (referenceUV_bareDegree r m)
  let C (j : Fin (referenceUV_bareDegree r m i)) :=
    referenceUV_bareChirality χ (⟨i, j⟩ : JetKernelOneStepInputSlots _)
  let y (j : Fin (referenceUV_bareDegree r m i)) :=
    x (referenceUV_bareSite (⟨i, j⟩ : JetKernelOneStepInputSlots _))
  have h (j : Fin (referenceUV_bareDegree r m i)) :
      G (F (e ⟨i,j⟩)) =
        ((if j.val % 2 = 0 then referenceUV_colourLinear blackVector
            (referenceUV_positionProbe L hL N (C j) (y j))
          else referenceUV_colourLinear whiteVector
            (referenceUV_positionProbe L hL N (C j) (-(y j)))), 0) := by
    have he : slot (e ⟨i,j⟩) = ⟨i,j⟩ := e.symm_apply_apply _
    have hcol : referenceUV_bareSlotBlack r m (e ⟨i,j⟩) = decide (j.val % 2 = 0) :=
      congrArg (fun t : JetKernelOneStepInputSlots (referenceUV_bareDegree r m) =>
        decide (t.2.val % 2 = 0)) he
    have hB : B (e ⟨i,j⟩) = referenceUV_positionProbe L hL N (C j) (y j) :=
      congrArg (fun t => referenceUV_positionProbe L hL N (referenceUV_bareChirality χ t)
        (x (referenceUV_bareSite t))) he
    have hW : W (e ⟨i,j⟩) = referenceUV_positionProbe L hL N (C j) (-(y j)) :=
      congrArg (fun t => referenceUV_positionProbe L hL N (referenceUV_bareChirality χ t)
        (-x (referenceUV_bareSite t))) he
    dsimp only [G, F, firstTreeOriginalFastVectors, LinearMap.prodMap_apply, LinearMap.id_apply, id]
    by_cases hj : j.val % 2 = 0 <;>
      simp [hcol, hj, hB, hW, referenceUV_colourLinear, Module.Basis.constr_apply_fintype]
  change ((jetKernelOneStepInputWords (referenceUV_bareDegree r m) i).map
    (fun j => ExteriorAlgebra.ι ℂ ((G ∘ F) j))).prod = _
  rw [jetKernelOneStepInputWords, List.map_ofFn]
  change (List.ofFn (fun j => ExteriorAlgebra.ι ℂ (G (F (e ⟨i,j⟩))))).prod = _
  simp only [h]
  by_cases hi : i.val < r
  · have H : referenceUV_bareDegree r m i = 4 := by simp [referenceUV_bareDegree, hi]
    unfold referenceDensitySpatialBareWord
    rw [dite_eq_left hi, map_mul, referenceDensityTorusDensity_eq_referenceUVPositionDensity,
      referenceDensityTorusDensity_eq_referenceUVPositionDensity]
    simp only [referenceUV_positionDensity, map_mul, ExteriorAlgebra.map_apply_ι,
      LinearMap.inl_apply]
    rw [List.ofFn_congr H]
    norm_num [C, y, referenceUV_bareChirality, referenceUV_bareSite, referenceUV_barePair,
      hi, List.ofFn_succ, Fin.val_cast, mul_assoc]
  · have H : referenceUV_bareDegree r m i = 2 := by simp [referenceUV_bareDegree, hi]
    unfold referenceDensitySpatialBareWord
    rw [dite_eq_right hi, referenceDensityTorusDensity_eq_referenceUVPositionDensity]
    simp only [referenceUV_positionDensity, map_mul, ExteriorAlgebra.map_apply_ι,
      LinearMap.inl_apply]
    rw [List.ofFn_congr H]
    norm_num [C, y, referenceUV_bareChirality, referenceUV_bareSite, referenceUV_bareSource,
      hi, List.ofFn_succ, Fin.val_cast,
      show 2*r + (i.val-r) = r+i.val by omega]

end TiltedIsing.Impl.RG
