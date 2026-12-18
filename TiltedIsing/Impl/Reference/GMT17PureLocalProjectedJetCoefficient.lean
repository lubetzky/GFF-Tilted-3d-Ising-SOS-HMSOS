-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteScale

/-! # Signed external projection of the jet connected coefficients

Both finite algebras retain the same low momenta. The projector changes
from the interleaved order to split colors, where the diagonal mode
restriction commutes with the connected coefficient.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

variable {D m : ℕ}

private theorem splitModeGen_phiIdx (a : Fin m) (plus : Bool) :
    splitModeGen m (Pi.single (phiIdx a plus) 1) =
      if plus then whiteVector a else blackVector a := by
  rw [single_eq_basisFun, splitModeGen, Module.Basis.constr_basis]
  have hlt : (phiIdx a plus).val < 2 * m := by
    have := a.isLt
    cases plus <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  rw [dif_pos hlt]
  have hdiv : (phiIdx a plus).val / 2 = a.val := by
    cases plus <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have he : (⟨(phiIdx a plus).val / 2, by omega⟩ : Fin m) = a := Fin.ext hdiv
  rw [he]
  cases plus <;> simp [phiIdx]

private theorem splitModeGen_extSiteMap (B W : Fin D → Fin m → ℂ) :
    splitModeGen m ∘ₗ phiEmbedGen ∘ₗ extSiteMap B W = firstStepGaussianLinearGeneratorMap B W := by
  refine (Pi.basisFun ℂ (Fin (2 * D))).ext fun j => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extSiteMap, Module.Basis.constr_basis,
    firstStepGaussianLinearGeneratorMap, Module.Basis.constr_basis]
  by_cases h : j.val < D
  · simp only [h, dite_true, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx,
      splitModeGen_phiIdx, Bool.false_eq_true, ite_false]
  · simp only [h, dite_false, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx,
      splitModeGen_phiIdx, ite_true]

private theorem firstStepGaussianLinearGeneratorMap_identity :
    firstStepGaussianLinearGeneratorMap (identityModeProbe m) (identityModeProbe m) =
      (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) := by
  refine (Pi.basisFun ℂ (Fin (2 * m))).ext fun j => ?_
  rw [firstStepGaussianLinearGeneratorMap, Module.Basis.constr_basis, LinearMap.id_apply,
    Pi.basisFun_apply]
  by_cases h : j.val < m
  · simp only [h, dite_true, identityModeProbe, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, blackVector]
    rfl
  · simp only [h, dite_false, identityModeProbe, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, whiteVector]
    congr 1
    apply Fin.ext
    simp
    omega

private theorem siteCov_identityModeProbe' (g : Fin m → ℂ) :
    siteCov (identityModeProbe m) (identityModeProbe m) g = Matrix.diagonal g := by
  have h : modeMask (Finset.univ : Finset (Fin m)) = identityModeProbe m := by
    funext i j
    simp [modeMask, identityModeProbe]
  rw [← h]
  exact siteCov_modeMask Finset.univ g (by simp)

/-- External embedding of the split mode algebra, in interleaved order. -/
@[expose] noncomputable def embedSplitModes (m : ℕ) : Algebra m →ₐ[ℂ] Alg m :=
  phiEmbed.comp (ExteriorAlgebra.map (extSiteMap (identityModeProbe m) (identityModeProbe m)))

/-- Project the external legs of the reference algebra to the retained pairs. -/
@[expose] noncomputable def projectPureLocalModes (S : Finset (Fin m)) : Alg m →ₐ[ℂ] Alg m :=
  (embedSplitModes m).comp ((restrictSiteModes S).comp (ExteriorAlgebra.map (splitModeGen m)))

theorem projectPureLocalModes_extSiteMap (S : Finset (Fin m)) (B W : Fin D → Fin m → ℂ)
    (Y : Algebra D) :
    projectPureLocalModes S (phiEmbed (ExteriorAlgebra.map (extSiteMap B W) Y)) =
      embedSplitModes m (restrictSiteModes S (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y)) := by
  have he : (ExteriorAlgebra.map (splitModeGen m)).comp
      (phiEmbed.comp (ExteriorAlgebra.map (extSiteMap B W))) =
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) := by
    simp only [phiEmbed, ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc]
    rw [splitModeGen_extSiteMap]
  exact congrArg (fun T => embedSplitModes m (restrictSiteModes S T)) (AlgHom.congr_fun he Y)

/-- The retained-mode projection keeps each external generator in the mask. -/
theorem projectPureLocalModes_phi (S : Finset (Fin m)) (plus : Bool) (a : Fin m) :
    projectPureLocalModes S (phi plus a) = if a ∈ S then phi plus a else 0 := by
  classical
  simp only [projectPureLocalModes, phi, gen, AlgHom.comp_apply,
    ExteriorAlgebra.map_apply_ι, splitModeGen_phiIdx, restrictSiteModes, embedSplitModes,
    phiEmbed]
  cases plus <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white]
  all_goals
    by_cases ha : a ∈ S
    · simp [modeMask, ha, extSiteMap_black, extSiteMap_white, identityModeProbe,
        Finset.sum_ite_eq, phiEmbedGen_phiGen_phiIdx]
    · simp [modeMask, ha]

/-- Restricting every external output leg identifies the connected
coefficients of the actual step with those of the retained-mode representative. -/
theorem projectPureLocalModes_stepLogCoefficient_eq_of_restrict (g : Fin m → ℂ)
    (S : Finset (Fin m)) (hg : ∀ i ∉ S, g i = 0) (Z : Algebra m)
    (B W : Fin D → Fin m → ℂ) (Y : Algebra D)
    (hrep : restrictSiteModes S Z = restrictSiteModes S
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y)) (n : ℕ) :
    projectPureLocalModes S (stepLogCoefficient g (substitute (embedSplitModes m Z)) n) =
      projectPureLocalModes S (phiEmbed (ExteriorAlgebra.map (extSiteMap B W)
        (siteLogCoefficient (siteCov B W g) Y n))) := by
  change projectPureLocalModes S (stepLogCoefficient g (substitute
    (phiEmbed (ExteriorAlgebra.map (extSiteMap (identityModeProbe m) (identityModeProbe m)) Z))) n) = _
  rw [stepLogCoefficient_eq_site, projectPureLocalModes_extSiteMap,
    projectPureLocalModes_extSiteMap, siteCov_identityModeProbe',
    firstStepGaussianLinearGeneratorMap_identity, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have h := restrictSiteModes_siteLogCoefficient_congr S g hg hrep n
  rw [siteLogCoefficient_map] at h
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, B i a * (Matrix.diagonal g) a b * W j b) =
      siteCov B W g := rfl
  rw [hC] at h
  exact congrArg (embedSplitModes m) h

private theorem modeMask_comp_of_subset {S T : Finset (Fin m)} (hST : S ⊆ T) :
    (firstStepGaussianLinearGeneratorMap (modeMask S) (modeMask S)).comp
        (firstStepGaussianLinearGeneratorMap (modeMask T) (modeMask T)) =
      firstStepGaussianLinearGeneratorMap (modeMask S) (modeMask S) := by
  have hb (R : Finset (Fin m)) (p : Fin m) :
      firstStepGaussianLinearGeneratorMap (modeMask R) (modeMask R) (blackVector p) =
        if p ∈ R then blackVector p else 0 := by
    rw [firstStepGaussianLinearGeneratorMap_black]
    by_cases hp : p ∈ R <;> simp [modeMask, hp, Finset.sum_ite_eq]
  have hw (R : Finset (Fin m)) (p : Fin m) :
      firstStepGaussianLinearGeneratorMap (modeMask R) (modeMask R) (whiteVector p) =
        if p ∈ R then whiteVector p else 0 := by
    rw [firstStepGaussianLinearGeneratorMap_white]
    by_cases hp : p ∈ R <;> simp [modeMask, hp, Finset.sum_ite_eq]
  refine (Pi.basisFun ℂ (Fin (2 * m))).ext fun j => ?_
  rw [LinearMap.comp_apply]
  by_cases h : j.val < m
  · let p : Fin m := ⟨j.val, h⟩
    have he : (Pi.basisFun ℂ (Fin (2 * m))) j = blackVector p := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he, hb T]
    by_cases hp : p ∈ T
    · rw [if_pos hp]
    · rw [if_neg hp, map_zero, hb S, if_neg (fun h => hp (hST h))]
  · let p : Fin m := ⟨j.val - m, by have := j.isLt; omega⟩
    have he : (Pi.basisFun ℂ (Fin (2 * m))) j = whiteVector p := by
      rw [Pi.basisFun_apply]
      unfold whiteVector
      congr 1
      apply Fin.ext
      simp [p]
      omega
    rw [he, hw T]
    by_cases hp : p ∈ T
    · rw [if_pos hp]
    · rw [if_neg hp, map_zero, hw S, if_neg (fun h => hp (hST h))]

/-- Restricting a second time to a subset of the modes gives the smaller
projection directly. -/
theorem restrictSiteModes_restrictSiteModes_of_subset {S T : Finset (Fin m)} (hST : S ⊆ T)
    (Z : Algebra m) :
    restrictSiteModes S (restrictSiteModes T Z) = restrictSiteModes S Z := by
  simp only [restrictSiteModes, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    modeMask_comp_of_subset hST]

/-- The two-block projection also composes when passing to a smaller
set of retained modes. -/
theorem projectPureLocalModes_projectPureLocalModes_of_subset {S T : Finset (Fin m)} (hST : S ⊆ T)
    (Z : Alg m) :
    projectPureLocalModes S (projectPureLocalModes T Z) = projectPureLocalModes S Z := by
  conv_lhs =>
    arg 2
    simp only [projectPureLocalModes, AlgHom.comp_apply]
  simp only [embedSplitModes, AlgHom.comp_apply] at *
  rw [projectPureLocalModes_extSiteMap, firstStepGaussianLinearGeneratorMap_identity,
    ExteriorAlgebra.map_id, AlgHom.id_apply, restrictSiteModes_restrictSiteModes_of_subset hST]
  rfl

end TiltedIsing.Impl.Reference.SiteCluster
