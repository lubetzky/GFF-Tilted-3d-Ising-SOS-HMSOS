-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialToMode
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # The actual Berezin perturbation in spatial and retained coordinates -/

@[expose] public section

open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The spatial-to-mode substitution intertwines the normalized fast
functional over the whole exterior algebra. The only remaining map
acts on the output fields. -/
theorem torusFirstStep_spatialFastFunctional_eq {T : RGTorusShape} {d k : ℕ}
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (S : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k)
    (X : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) :
    let F := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    let P := torusFirstStepSignedColourSwap (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
    externalCovarianceFunctional (torusFirstTreesActualFastModeCovariance D y)
      (ExteriorAlgebra.map ((F.comp P).prodMap S) X) =
      ExteriorAlgebra.map S (externalCovarianceFunctional
        (torusFirstTreesPhysicalSiteCovariance T D y) X) := by
  intro F P
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let C := torusFirstTreesActualFastModeCovariance (T := T) D y
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    torusFirstStepModeGauge y * torusFirstStepActualFastQuotientValue D y
      ((torusFirstStepWhiteModeIndex T).symm j - (torusFirstStepBlackModeIndex T).symm i)
  have hF : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map F).toLinearMap =
      gaussianCovarianceFunctional H := by
    dsimp only [F,C,H]
    rw [torusFirstStep_actualFourier_eq_linearGeneratorMap y,
      firstStepGaussianLinearFunctional_naturality,torusFirstStep_actualFastSiteCovariance_pullback]
  have hH : H.transpose = torusFirstTreesPhysicalSiteCovariance T D y := by
    ext i j
    simp only [H,Matrix.transpose_apply,Matrix.of_apply,torusFirstTreesPhysicalSiteCovariance]
    have h := torusFirstStep_actualPairDisplacement
      (rgBerezinCoordinateIndex T j) (rgBerezinCoordinateIndex T i)
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
    rfl
  have hFP : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map (F.comp P)).toLinearMap =
      gaussianCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T D y) := by
    rw [← ExteriorAlgebra.map_comp_map]
    change ((gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map F).toLinearMap).comp
      (ExteriorAlgebra.map P).toLinearMap = _
    rw [hF,torusFirstStep_signedColourSwap_covariance,hH]
  let J := (F.comp P).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let E := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap S
  have he : (F.comp P).prodMap S = E.comp J := rfl
  rw [he,← ExteriorAlgebra.map_comp_map,AlgHom.comp_apply]
  rw [show externalCovarianceFunctional C
      (ExteriorAlgebra.map E (ExteriorAlgebra.map J X)) = ExteriorAlgebra.map S
        (externalCovarianceFunctional C (ExteriorAlgebra.map J X)) from
      LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C S) _]
  exact congrArg (ExteriorAlgebra.map S) (LinearMap.congr_fun
    (torusFirstStep_fastFunctional_naturality_of_fast C _ (F.comp P) hFP) X)

/-- Split the actual site Fourier field into its full fast coordinate
and the same field restricted to the retained slow coordinates. -/
noncomputable def torusFirstStepSiteFastSlowMap (T : RGTorusShape)
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
        GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T D y))) :=
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  f.prod ((firstStepRetainedGeneratorProjection (torusFirstStepRetainedModeEmbedding T D y)).comp f)

/-- The substitution from the patch's original physical site fields
to the shifted fast and slow mode fields. -/
noncomputable def torusFirstStepSpatialFastSlowMap {T : RGTorusShape} {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
        GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y))) :=
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap.comp
    (torusFirstStepSignedColourSwap _)
  f.prodMap (torusFirstStepSpatialOutputToRetained D y rB rW out)

/-- The actual signed spatial insertion agrees after substitution with
the original Berezin interaction and free-source insertion. This is
an equality of exterior polynomials with the original pair order. -/
theorem torusFirstStep_spatialInsertion_eq {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} {d : ℕ} (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (F : Finset (RGTorusEdgeOrbit T)) (source : RGTorusEdgeOrbit T → ℂ)
    (hsupport : ∀ e ∉ F, source e = 0) :
    let w := D.cutoff.weights
    let base := torusFirstTreesInputBaseScalar (F := F) A β ξ hT w y
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput D y rB rW out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        (base p * torusFirstTreesInputSourceFactor source p))
    ExteriorAlgebra.map (torusFirstStepSpatialFastSlowMap D y rB rW out) (∑ p, X p) =
      ExteriorAlgebra.map (torusFirstStepSiteFastSlowMap T D.cutoff y)
        (torusFirstStepRGInsertion A β ξ T hT w y source) := by
  intro w base X
  let H := torusFirstStepSiteFastSlowMap T D.cutoff y
  let J := torusFirstStepSpatialFastSlowMap D y rB rW out
  let ix := (rgBerezinCoordinateIndex T).symm
  let bare (P : RGTorusPattern T) :=
    (P.val.toList.map fun e => pair (ix (rgBerezinBlackEndpoint e).1)
      (ix (rgBerezinWhiteEndpoint e).1)).prod
  have hb i : J (torusFirstTreesPhysicalSiteVector T D y rB rW out (i,0)) =
      -H (blackVector i) := by
    apply Prod.ext
    · simp [J,H,torusFirstStepSpatialFastSlowMap,torusFirstStepSiteFastSlowMap,
        torusFirstTreesPhysicalSiteVector]
    · change torusFirstStepSpatialOutputToRetained D y rB rW out
        (torusFirstTreesPhysicalSiteVector T D y rB rW out (i,0)).2 = _
      rw [torusFirstStep_spatialSiteVector_toRetained D y rB rW hrB hrW out hsep (i,0)]
      simp [H,torusFirstStepSiteFastSlowMap,torusFirstTreesPhysicalSiteVector]
  have hw i : J (torusFirstTreesPhysicalSiteVector T D y rB rW out (i,1)) =
      H (whiteVector i) := by
    apply Prod.ext
    · simp [J,H,torusFirstStepSpatialFastSlowMap,torusFirstStepSiteFastSlowMap,
        torusFirstTreesPhysicalSiteVector,show (1 : Fin 2) ≠ 0 by decide]
    · change torusFirstStepSpatialOutputToRetained D y rB rW out
        (torusFirstTreesPhysicalSiteVector T D y rB rW out (i,1)).2 = _
      rw [torusFirstStep_spatialSiteVector_toRetained D y rB rW hrB hrW out hsep (i,1)]
      simp [H,torusFirstStepSiteFastSlowMap,torusFirstTreesPhysicalSiteVector,show (1 : Fin 2) ≠ 0 by decide]
  have hm p : (ExteriorAlgebra.map J) (X p) = ExteriorAlgebra.map H
      ((base p * torusFirstTreesInputSourceFactor source p) • bare (torusFirstTreesInputPattern p)) := by
    have e := torusFirstTrees_signedSiteInput_map D y rB rW out (torusFirstTreesInputPattern p)
      (base p * torusFirstTreesInputSourceFactor source p) J (H ∘ blackVector) (H ∘ whiteVector) hb hw
    dsimp only at e
    rw [show X p = _ from rfl,e,map_smul]
    unfold bare
    rw [map_list_prod]
    simp only [List.map_map,Function.comp_def,map_mul,pair,psiB,psiW,ExteriorAlgebra.map_apply_ι]
    rfl
  change ExteriorAlgebra.map J (∑ p, X p) = ExteriorAlgebra.map H _
  rw [map_sum]
  simp_rw [hm]
  rw [← map_sum]
  congr 1
  rw [Fintype.sum_sum_type]
  have hPat : (∑ P : RGTorusPattern T,
      (base (.inl P) * torusFirstTreesInputSourceFactor (F := F) source (.inl P)) • bare P) =
      rgBerezinPatternPotential A β ξ T hT w y source := by
    unfold rgBerezinPatternPotential
    apply Finset.sum_congr rfl
    intro P _
    rw [rgBerezinEdgeTermList_factor]
    simp only [base,torusFirstTreesInputBaseScalar,torusFirstTreesInputSourceFactor,
      rgTorusLabelledCoefficient,rgTorusPatternSourceMultiplier,smul_smul,bare]
    rw [Finset.prod_map_toList,Finset.prod_mul_distrib,mul_assoc]
  have hFree : (∑ e : F,
      (base (.inr e) * torusFirstTreesInputSourceFactor source (.inr e)) •
        bare (torusFirstTreesFreeSourcePattern e.val)) =
      rgBerezinFreeSource T w y source - rgBerezinFreeSource T w y (fun _ => 0) := by
    let term e := rgBerezinEdgeTerm T w y source e -
      rgBerezinEdgeTerm T w y (fun _ => 0) e
    have hrestrict : ∑ e ∈ F, term e = ∑ e, term e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      unfold term
      rw [rgBerezinEdgeTerm,rgBerezinEdgeTerm,hsupport e he,sub_self]
    unfold rgBerezinFreeSource rgBerezinEdges
    rw [← Finset.sum_sub_distrib]
    change _ = ∑ e, term e
    rw [← hrestrict,← Finset.sum_attach F]
    apply Finset.sum_congr rfl
    intro e he
    simp only [base,torusFirstTreesInputBaseScalar,torusFirstTreesInputSourceFactor,
      bare,torusFirstTreesFreeSourcePattern,Finset.toList_singleton,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,term,rgBerezinEdgeTerm,Complex.exp_zero]
    rw [mul_sub,sub_smul,mul_one]
  simp only [torusFirstTreesInputPattern]
  rw [hPat,hFree,torusFirstStepRGInsertion]
  abel

end TiltedIsing.Impl.RG
