-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
public import TiltedIsing.Impl.RG.TorusFirstStepFastSiteCumulants
import Mathlib.Tactic

/-! # Restricting a Gaussian to the genuinely fast coordinates -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Reindex both colours of a mode field by the same coordinate map. -/
noncomputable def firstStepColourReindex {n k : ℕ} (f : Fin k → Fin n) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace k := by
  let r : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ((Fin k → ℂ) × (Fin k → ℂ)) :=
    { toFun := fun b => (b.1 ∘ f,b.2 ∘ f)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (torusFirstStepGeneratorColorEquiv k).symm.toLinearMap.comp
    (r.comp (torusFirstStepGeneratorColorEquiv n).toLinearMap)

private theorem generatorColorEquiv_black {n : ℕ} (i : Fin n) :
    torusFirstStepGeneratorColorEquiv n (blackVector i) = (Pi.single i 1,0) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv,blackVector,Pi.single_apply,Fin.ext_iff]
  · simp [torusFirstStepGeneratorColorEquiv,blackVector,Pi.single_apply,Fin.ext_iff,
      show n+j.val ≠ i.val by omega]

private theorem generatorColorEquiv_white {n : ℕ} (i : Fin n) :
    torusFirstStepGeneratorColorEquiv n (whiteVector i) = (0,Pi.single i 1) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv,whiteVector,Pi.single_apply,Fin.ext_iff,
      show j.val ≠ n+i.val by omega]
  · simp [torusFirstStepGeneratorColorEquiv,whiteVector,Pi.single_apply,Fin.ext_iff]

/-- The matrix of the simultaneous colour reindexing has exactly the
indicator of the original index in each row. -/
theorem firstStepColourReindex_eq_generatorMap {n k : ℕ} (f : Fin k → Fin n) :
    firstStepColourReindex f =
      firstStepGaussianLinearGeneratorMap
        (fun i j => if f j = i then 1 else 0) (fun i j => if f j = i then 1 else 0) := by
  let E := torusFirstStepGeneratorColorEquiv
  let v (i : Fin n) (j : Fin k) : ℂ := if f j = i then 1 else 0
  have hf (i : Fin n) :
      (∑ j : Fin k, v i j • Pi.single j (1 : ℂ)) = fun j => v i j := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj
      simp [haj,Ne.symm haj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hb (i : Fin n) : firstStepColourReindex f (blackVector i) =
      ∑ j, v i j • blackVector j := by
    apply (E k).injective
    simp only [E,firstStepColourReindex,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,generatorColorEquiv_black,map_sum,map_smul]
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_smul, Prod.snd_smul]
    · change (Pi.single i (1 : ℂ)) ∘ f = ∑ j : Fin k, v i j • Pi.single j 1
      rw [hf]
      funext j
      simp [v,Pi.single_apply,Function.comp_def,eq_comm]
    · simp
  have hw (i : Fin n) : firstStepColourReindex f (whiteVector i) =
      ∑ j, v i j • whiteVector j := by
    apply (E k).injective
    simp only [E,firstStepColourReindex,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,generatorColorEquiv_white,map_sum,map_smul]
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_smul, Prod.snd_smul]
    · simp
    · change (Pi.single i (1 : ℂ)) ∘ f = ∑ j : Fin k, v i j • Pi.single j 1
      rw [hf]
      funext j
      simp [v,Pi.single_apply,Function.comp_def,eq_comm]
  apply (Pi.basisFun ℂ (Fin (2*n))).ext
  intro j
  rw [Pi.basisFun_apply]
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val,hj⟩
    have he : Pi.single j (1 : ℂ) = blackVector i := rfl
    rw [he,hb,firstStepGaussianLinearGeneratorMap_black]
  · let i : Fin n := ⟨j.val-n,by omega⟩
    have he : Pi.single j (1 : ℂ) = whiteVector i := by
      unfold whiteVector
      congr 1
      exact Fin.ext (by dsimp [i]; omega)
    rw [he,hw,firstStepGaussianLinearGeneratorMap_white]

/-- The strictly fast modes occupy the coordinates where the cutoff
is below one. Each deleted covariance row is identically zero. -/
noncomputable def firstStepFastModeEmbedding {n : ℕ} (χ : Fin n → ℝ) :
    Fin (Fintype.card (FirstStepConvolutionFast χ)) ↪ Fin n :=
  (Fintype.equivFin (FirstStepConvolutionFast χ)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

private theorem retainedColourProjection_eq {n k : ℕ} (f : Fin k ↪ Fin n) :
    firstStepRetainedGeneratorProjection f =
      firstStepGaussianLinearGeneratorMap
        (fun i j => if f j = i then 1 else 0) (fun i j => if f j = i then 1 else 0) := by
  change firstStepColourReindex f = _
  exact firstStepColourReindex_eq_generatorMap f

/-- Restricting the diagonal covariance to its nonzero carrier gives
the same normalized exterior functional. This includes zero matrices. -/
theorem firstStep_diagonalCovariance_restriction {n k : ℕ} (f : Fin k ↪ Fin n)
    (g : Fin n → ℂ) (hg : ∀ i, i ∉ Set.range f → g i = 0) :
    (gaussianCovarianceFunctional (Matrix.diagonal (g ∘ f))).comp
      (ExteriorAlgebra.map (firstStepRetainedGeneratorProjection f)).toLinearMap =
      gaussianCovarianceFunctional (Matrix.diagonal g) := by
  rw [retainedColourProjection_eq,firstStepGaussianLinearFunctional_naturality]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have hs (a : Fin k) :
      (∑ b, (if f a = i then (1:ℂ) else 0) * Matrix.diagonal (g ∘ f) a b *
          (if f b = j then (1:ℂ) else 0)) =
      (if f a = i then 1 else 0) * g (f a) * (if f a = j then 1 else 0) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hab
      simp [Matrix.diagonal_apply,Ne.symm hab]
    · simp
  simp_rw [hs]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hi
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [f.injective.ne hba]
      · simp
    · rw [hg i hi]
      apply Finset.sum_eq_zero
      intro a _
      have ha : f a ≠ i := fun h => hi ⟨a,h⟩
      simp [ha]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : f a = i
    · simp [ha,hij]
    · simp [ha]

/-- The normalized Gaussian expectation with zero rows in the whole
fast copy equals the expectation on the strict fast block. The slow
field is left in the same numbered carrier on both sides. -/
theorem firstStep_fastConvolution_restrict {n : ℕ}
    (χ : Fin n → ℝ) (g : Fin n → ℂ)
    (hg : ∀ i, 1 ≤ χ i → g i = 0) (X : Algebra n) :
    let F := FirstStepConvolutionFast χ
    let S := FirstStepConvolutionSlow χ
    let m := Fintype.card F
    let k := Fintype.card S
    let b := firstStepFastModeEmbedding χ
    let s : Fin k ↪ Fin n :=
      (Fintype.equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype _)
    let E := torusFirstStepGeneratorColorEquiv
    let L := torusFirstTreesColorConvolutionLift s
    let whole := (E (n+k)).symm.toLinearMap.comp ((L.prodMap L).comp (E n).toLinearMap)
    firstStepGaussianConvolutionPartial m k (Matrix.diagonal (g ∘ b))
        (firstStepConvolutionSubstitution χ X) =
      firstStepGaussianConvolutionPartial n k (Matrix.diagonal g) (ExteriorAlgebra.map whole X) := by
  intro F S m k b s E L whole
  have hzero (i : Fin n) (hi : i ∉ Set.range b) : g i = 0 := by
    apply hg
    by_contra! h
    refine hi ⟨Fintype.equivFin F ⟨i,h⟩,?_⟩
    simp [b, F, firstStepFastModeEmbedding]
  have hb (j : Fin m) : firstStepConvolutionMode χ (Fin.castAdd k j) = b j := by
    simp [firstStepConvolutionMode, firstStepFastModeEmbedding, b, m, k, F, S,
      finSumFinEquiv_symm_apply_castAdd]
  have hs (j : Fin k) : firstStepConvolutionMode χ (Fin.natAdd m j) = s j := by
    simp [firstStepConvolutionMode, s, m, k, F, S, finSumFinEquiv_symm_apply_natAdd]
  have hwhole : (firstStepJointGeneratorSplit n k).comp whole =
      LinearMap.id.prod (firstStepRetainedGeneratorProjection s) := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourLift s v
  have hstrict : (firstStepJointGeneratorSplit m k).comp
      (firstStepColourReindex (firstStepConvolutionMode χ)) =
      (firstStepRetainedGeneratorProjection b).prod (firstStepRetainedGeneratorProjection s) := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourReindex (firstStepConvolutionMode χ) b s hb hs v
  have hprod := torusFirstStep_fastFunctional_naturality_of_fast (d := k)
    (Matrix.diagonal (g ∘ b)) (Matrix.diagonal g)
    (firstStepRetainedGeneratorProjection b) (firstStep_diagonalCovariance_restriction b g hzero)
  have hsub : firstStepConvolutionSubstitution χ =
      ExteriorAlgebra.map (firstStepColourReindex (firstStepConvolutionMode χ)) := by
    rw [firstStepColourReindex_eq_generatorMap]
    rfl
  rw [hsub, firstStepGaussianConvolutionPartial_eq_external _ (Matrix.diagonal_transpose _),
    firstStepGaussianConvolutionPartial_eq_external _ (Matrix.diagonal_transpose _),
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hstrict,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hwhole]
  have hmap :
      (firstStepRetainedGeneratorProjection b).prod (firstStepRetainedGeneratorProjection s) =
        ((firstStepRetainedGeneratorProjection b).prodMap (LinearMap.id : GeneratorSpace k →ₗ[ℂ] _)).comp
          (LinearMap.id.prod (firstStepRetainedGeneratorProjection s)) := by
    rfl
  rw [hmap, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact LinearMap.congr_fun hprod _

end TiltedIsing.Impl.RG
