-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
import Mathlib.Tactic

/-! # The original moving one-edge vertex at the ultraviolet step -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The signed bare planar singleton is the normalized Gaussian
expectation of the original ordered black–white source vertex.
The activity is the planar edge coefficient and the external
vectors come from the actual moving first-step data
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_singleton
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → HexCoord)
    (U : Finset (Fin (2 * d))) :
    let S : Fin 1 → SelectedPatchSupport 1 0 := fun _ => firstSourceFreePatch E.toFirstSourceEdge
    let ext := firstStepFamilyPatchOriginalExternal S K q c site
    let G := firstStepFamilyPatchOriginalCovariance S K q
    torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U ⟨0, fun _ => .inr E⟩ =
      (monomialBasis d).coord U (externalCovarianceFunctional G
        (rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val •
          (ExteriorAlgebra.ι ℂ (firstTreePatchFullVector ext (⟨0, 0⟩, true)) *
           ExteriorAlgebra.ι ℂ (firstTreePatchFullVector ext (⟨0, 0⟩, false))))) := by
  classical
  intro S ext G
  have hCum (p : Fin 1 → FirstSourceCombinedInput) (a : Fin 1 → ℂ) :
      let B (v : Fin 1) := (firstSourceCombinedData L M (p v)).2.2
      let ext' := firstStepFamilyPatchOriginalExternal B K q c site
      movingFirstSourceCombinedCumulant (r := 0) L M K q c site p a =
        externalCovarianceFunctional (firstStepFamilyPatchOriginalCovariance B K q)
          (a 0 • ((firstSourceCombinedWord L M (p 0)).map
            (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector ext' (⟨0, x.1⟩, x.2)))).prod) := by
    intro B ext'
    unfold movingFirstSourceCombinedCumulant
    dsimp only
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton]
    exact externalCovarianceFunctional_doubled _ _
  unfold torusFirstTreesMovingMarkedPlanarTerm
  dsimp only
  rw [hCum]
  simp only [map_smul, smul_eq_mul]
  simp [TorusFirstTreesPlanarInput.edges, TorusFirstTreesPlanarInput.bareCoefficient,
    TorusFirstTreesPlanarInput.combined, firstSourceCombinedData, firstSourceCombinedWord,
    Finset.filter_singleton, ext, G, S]
  left
  let b := ExteriorAlgebra.ι ℂ (firstTreePatchFullVector ext (⟨0, 0⟩, true))
  let w := ExteriorAlgebra.ι ℂ (firstTreePatchFullVector ext (⟨0, 0⟩, false))
  have hword : [b, w].prod = b * w := by simp
  exact congrArg (fun z => (monomialBasis d).coord U (externalCovarianceFunctional G z)) hword

/-- A bare source vertex has only its scalar contraction and its
retained slow bilinear after the fast expectation. Terms with one
fast and one slow leg vanish by Gaussian color balance
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem externalCovarianceFunctional_bareSourcePair {n d : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n) (B W : GeneratorSpace d) :
    externalCovarianceFunctional G
      (ExteriorAlgebra.ι ℂ (blackVector b, B) * ExteriorAlgebra.ι ℂ (whiteVector w, W)) =
      G b w • (1 : Algebra d) + ExteriorAlgebra.ι ℂ B * ExteriorAlgebra.ι ℂ W := by
  let I := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
  let J := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
  let f := externalCovarianceFunctional (d := d) G
  have hsep (X : Algebra n) (Y : Algebra d) :
      f (I X * J Y) = gaussianCovarianceFunctional G X • Y :=
    externalCovarianceFunctional_separated G X Y
  have hsplit (x : GeneratorSpace n) (y : GeneratorSpace d) :
      ExteriorAlgebra.ι ℂ (x, y) = I (ExteriorAlgebra.ι ℂ x) + J (ExteriorAlgebra.ι ℂ y) := by
    simp only [I, J, ExteriorAlgebra.map_apply_ι, LinearMap.inl_apply, LinearMap.inr_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hBlack : gaussianCovarianceFunctional G (ExteriorAlgebra.ι ℂ (blackVector b)) = 0 := by
    simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply] using
      gaussianCovarianceFunctional_unbalanced G (fun _ : Fin 1 => b) (Fin.elim0 : Fin 0 → Fin n)
        (by decide)
  have hWhite : gaussianCovarianceFunctional G (ExteriorAlgebra.ι ℂ (whiteVector w)) = 0 := by
    simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply] using
      gaussianCovarianceFunctional_unbalanced G (Fin.elim0 : Fin 0 → Fin n) (fun _ : Fin 1 => w)
        (by decide)
  have hPair : gaussianCovarianceFunctional G
      (ExteriorAlgebra.ι ℂ (blackVector b) * ExteriorAlgebra.ι ℂ (whiteVector w)) = G b w := by
    simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply, pairNormalization,
      Matrix.det_fin_one] using
      gaussianCovarianceFunctional_colourWord G (fun _ : Fin 1 => b) (fun _ : Fin 1 => w)
  have hOne : gaussianCovarianceFunctional G (1 : Algebra n) = 1 := by
    simpa [gaussianColourWord, pairNormalization] using
      gaussianCovarianceFunctional_colourWord G (Fin.elim0 : Fin 0 → Fin n) Fin.elim0
  have hflip : J (ExteriorAlgebra.ι ℂ B) * I (ExteriorAlgebra.ι ℂ (whiteVector w)) =
      -(I (ExteriorAlgebra.ι ℂ (whiteVector w)) * J (ExteriorAlgebra.ι ℂ B)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [I, J, ExteriorAlgebra.map_apply_ι] using
      ExteriorAlgebra.ι_add_mul_swap (R := ℂ)
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d) B)
        (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) (whiteVector w))
  have hFast :
      f (I (ExteriorAlgebra.ι ℂ (blackVector b)) * I (ExteriorAlgebra.ι ℂ (whiteVector w))) =
        G b w • (1 : Algebra d) := by
    simpa only [map_mul, map_one, mul_one, hPair] using
      hsep (ExteriorAlgebra.ι ℂ (blackVector b) * ExteriorAlgebra.ι ℂ (whiteVector w)) 1
  have hSlow :
      f (J (ExteriorAlgebra.ι ℂ B) * J (ExteriorAlgebra.ι ℂ W)) =
        ExteriorAlgebra.ι ℂ B * ExteriorAlgebra.ι ℂ W := by
    simpa only [map_mul, map_one, one_mul, hOne, one_smul] using
      hsep 1 (ExteriorAlgebra.ι ℂ B * ExteriorAlgebra.ι ℂ W)
  change f _ = _
  simp only [hsplit, add_mul, mul_add, map_add, hFast, hSlow, hflip, map_neg, hsep, hBlack,
    hWhite, zero_smul, neg_zero, add_zero, zero_add]

/-- Every nonempty output of the moving bare vertex is read directly
from the two retained slow rows. This removes the fast covariance
from its field part while preserving the physical order and weight
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_singleton_nonempty
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → HexCoord)
    (U : Finset (Fin (2 * d))) (hU : U.Nonempty) :
    let S : Fin 1 → SelectedPatchSupport 1 0 := fun _ => firstSourceFreePatch E.toFirstSourceEdge
    let ext := firstStepFamilyPatchOriginalExternal S K q c site
    torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U ⟨0, fun _ => .inr E⟩ =
      rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val *
        (monomialBasis d).coord U
          (ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, true)) *
           ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, false))) := by
  intro S ext
  let G := firstStepFamilyPatchOriginalCovariance S K q
  let j := (firstTreePatchEnum (fun _ : Fin 1 => 1)).symm ⟨0, 0⟩
  rw [torusFirstTrees_movingMarkedPlanarTerm_singleton]
  dsimp only
  rw [map_smul]
  change (monomialBasis d).coord U (_ • externalCovarianceFunctional G
    (ExteriorAlgebra.ι ℂ (blackVector j, ext (⟨0, 0⟩, true)) *
     ExteriorAlgebra.ι ℂ (whiteVector j, ext (⟨0, 0⟩, false)))) = _
  have hz : (monomialBasis d).coord U (1 : Algebra d) = 0 := by
    rw [← monomialBasis_empty d]
    simp [Module.Basis.coord_apply, hU.ne_empty]
  simp only [externalCovarianceFunctional_bareSourcePair, map_smul, map_add, hz,
    smul_eq_mul, mul_zero, zero_add]

end TiltedIsing.Impl.RG
