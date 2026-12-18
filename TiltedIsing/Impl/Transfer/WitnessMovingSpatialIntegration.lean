-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialKernel
public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegration
public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialOutput
import Mathlib.Tactic

/-! # The matched Gaussian quotient in retained Fourier coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- Fourier restriction to the modes where the matched cutoff is positive. -/
def witnessMovingRetainedEmbedding (T : RGTorusShape) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) :
    Fin (Fintype.card (FirstStepConvolutionSlow (witnessMovingModeCutoff T y P))) ↪
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  (Fintype.equivFin (FirstStepConvolutionSlow (witnessMovingModeCutoff T y P))).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

/-- The original site field in simultaneous full-fast and retained coordinates. -/
def witnessSiteFastSlowEmbeddingMap (T : RGTorusShape) (y : Fin 3 → ℂ) {k : ℕ}
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × GeneratorSpace k) :=
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  f.prod ((firstStepRetainedGeneratorProjection slow).comp f)

/-- The matching change of coordinates for a spatial input with exterior-profile fields. -/
def witnessSpatialFastSlowEmbeddingMap {T : RGTorusShape} {d k : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :=
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap.comp
    (torusFirstStepSignedColourSwap _)
  f.prodMap (witnessSpatialOutputToEmbedding y rB rW slow out)

/-- The site-to-spatial generator identities of the first step (`hb`, `hw` in the proof of
`torusFirstStep_spatialInsertion_eq`), for one site and its colour label. -/
theorem witnessSpatial_siteVector_map_toEmbedding_of_plateau {T : RGTorusShape} {d k : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hplateau : ∀ j, torusFirstStepActualExternalSymbol cut y 0
      ((torusFirstStepCharacterModeIndex T).symm (slow j)) = 1)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    witnessSpatialFastSlowEmbeddingMap y rB rW slow out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 0)) =
      -witnessSiteFastSlowEmbeddingMap T y slow (blackVector i) ∧
    witnessSpatialFastSlowEmbeddingMap y rB rW slow out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 1)) =
      witnessSiteFastSlowEmbeddingMap T y slow (whiteVector i) := by
  constructor
  · apply Prod.ext
    · simp [witnessSpatialFastSlowEmbeddingMap, witnessSiteFastSlowEmbeddingMap,
        torusFirstTreesPhysicalSiteVector]
    · change witnessSpatialOutputToEmbedding y rB rW slow out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 0)).2 = _
      rw [witnessSpatialSiteVector_toEmbedding_of_plateau cut y rB rW hrB hrW out slow hplateau (i, 0)]
      simp [witnessSiteFastSlowEmbeddingMap, torusFirstTreesPhysicalSiteVector]
  · apply Prod.ext
    · simp [witnessSpatialFastSlowEmbeddingMap, witnessSiteFastSlowEmbeddingMap,
        torusFirstTreesPhysicalSiteVector, show (1 : Fin 2) ≠ 0 by decide]
    · change witnessSpatialOutputToEmbedding y rB rW slow out
        (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 1)).2 = _
      rw [witnessSpatialSiteVector_toEmbedding_of_plateau cut y rB rW hrB hrW out slow hplateau (i, 1)]
      simp [witnessSiteFastSlowEmbeddingMap, torusFirstTreesPhysicalSiteVector,
        show (1 : Fin 2) ≠ 0 by decide]

/-- One signed pattern input agrees with its labelled edge product after the fast/slow substitution. -/
theorem witnessSpatial_patternInput_map_toEmbedding_of_plateau {T : RGTorusShape} {d k : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hplateau : ∀ j, torusFirstStepActualExternalSymbol cut y 0
      ((torusFirstStepCharacterModeIndex T).symm (slow j)) = 1)
    (P : RGTorusPattern T) (b : ℂ) :
    ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y rB rW slow out)
        (torusFirstTreesPhysicalSiteInput cut y rB rW out P
          (torusFirstTreesPatchInputSign P * (b * ∏ e ∈ P.1,
            rgBerezinEdgeCoefficient T cut.cutoff.weights y e))) =
      ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
        (b • (P.1.toList.map (rgBerezinEdgeTerm T cut.cutoff.weights y (fun _ => 0))).prod) := by
  let H := witnessSiteFastSlowEmbeddingMap T y slow
  let J := witnessSpatialFastSlowEmbeddingMap y rB rW slow out
  have hb i := (witnessSpatial_siteVector_map_toEmbedding_of_plateau cut y rB rW hrB hrW out slow hplateau i).1
  have hw i := (witnessSpatial_siteVector_map_toEmbedding_of_plateau cut y rB rW hrB hrW out slow hplateau i).2
  have e := torusFirstTrees_signedSiteInput_map cut y rB rW out P
    (b * ∏ e ∈ P.1, rgBerezinEdgeCoefficient T cut.cutoff.weights y e) J
    (H ∘ blackVector) (H ∘ whiteVector) hb hw
  dsimp only at e
  rw [e, rgBerezinEdgeTermList_factor, smul_smul, map_smul, map_list_prod, List.map_map]
  simp only [Complex.exp_zero, mul_one, Finset.prod_map_toList]
  congr 1
  simp only [Function.comp_def, map_mul, pair, psiB, psiW, ExteriorAlgebra.map_apply_ι]
  rfl

/-- The spatial witness insertion agrees with `B_{x,s}` after the fast/slow substitution. -/
theorem witnessSpatialInsertion_map_toEmbedding_of_plateau {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d k : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hplateau : ∀ j, torusFirstStepActualExternalSymbol cut y 0
      ((torusFirstStepCharacterModeIndex T).symm (slow j)) = 1) :
    ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) slow out)
        (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out) =
      ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
        (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs
          cut.cutoff.weights y) := by
  have hd := (Real.sqrt_pos.mpr cut.cutoff.d.property).ne'
  rw [overlappingWitnessInsertionPolynomialEnv_eq_patternSum, map_sum]
  unfold witnessSpatialInsertion
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro P _
  unfold witnessLabelledCoefficient
  exact witnessSpatial_patternInput_map_toEmbedding_of_plateau cut y _ _ (div_ne_zero hc hd) (mul_ne_zero hc hd) out slow hplateau P _

/-- The zero-source interaction has the same field substitution as the marked polynomial. -/
theorem witnessSpatialInteraction_map_toEmbedding_of_plateau {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) (hc : c ≠ 0) {d k : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hplateau : ∀ j, torusFirstStepActualExternalSymbol cut y 0
      ((torusFirstStepCharacterModeIndex T).symm (slow j)) = 1) :
    ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) slow out) (witnessSpatialInteraction D β ξ hT cut y c out) =
      ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
        (torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)) := by
  have hd := (Real.sqrt_pos.mpr cut.cutoff.d.property).ne'
  rw [torusFirstStepRGInsertion, add_sub_cancel_left, rgBerezinPatternPotential]
  unfold witnessSpatialInteraction TorusFirstTreesInput
  rw [Fintype.sum_sum_type]
  have : IsEmpty (↑(∅ : Finset (RGTorusEdgeOrbit T))) :=
    ⟨fun e => Finset.notMem_empty e.1 e.2⟩
  simp only [Finset.sum_of_isEmpty, add_zero, map_sum]
  apply Finset.sum_congr rfl
  intro P _
  simp only [torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
    torusFirstTreesInputSourceFactor, rgTorusLabelledCoefficient, rgTorusPatternSourceMultiplier,
    Complex.exp_zero, Finset.prod_const_one, mul_one, mul_assoc]
  exact witnessSpatial_patternInput_map_toEmbedding_of_plateau cut y _ _
    (div_ne_zero hc hd) (mul_ne_zero hc hd) out slow hplateau P _

/-- Gaussian integration of the original site integrand with the matched covariance. -/
def witnessMovingIntegration (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Algebra (Fintype.card (FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z)))) :=
  let P := sourceFastSetup F z
  let χ := witnessMovingModeCutoff T y P
  let p := fun i => torusFirstStepActualModeMomentum y
    ((torusFirstStepCharacterModeIndex T).symm i)
  firstStepGaussianConvolutionPartial _ _ (firstStepConvolutionFastCovariance (P.mu ∘ p) χ)
    (firstStepConvolutionSubstitution χ
      (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap X))

set_option backward.isDefEq.respectTransparency false in
/-- If the site and spatial integrands agree after field substitution, the exact fast expectation
can be computed in space and then restricted to the matched retained fields (Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingIntegration_eq_map_of_spatial {T : RGTorusShape} {d : ℕ}
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (X' : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d)
    (h : ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y rB rW
        (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out) X' =
      ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y
        (witnessMovingRetainedEmbedding T y (sourceFastSetup F z))) X) :
    witnessMovingIntegration T y F z X =
      ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW
        (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out)
        (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y) X') := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let P := sourceFastSetup F z
  let p := fun i => torusFirstStepActualModeMomentum y
    ((torusFirstStepCharacterModeIndex T).symm i)
  let χ := witnessMovingModeCutoff T y P
  let k := Fintype.card (FirstStepConvolutionSlow χ)
  let slow := witnessMovingRetainedEmbedding T y P
  let G := Matrix.diagonal (movingFastCovarianceSymbol P ∘ p)
  let E := torusFirstStepGeneratorColorEquiv
  let L := torusFirstTreesColorConvolutionLift slow
  let whole := (E (n + k)).symm.toLinearMap.comp ((L.prodMap L).comp (E n).toLinearMap)
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  have hsplit : (firstStepJointGeneratorSplit n k).comp (whole.comp f) =
      witnessSiteFastSlowEmbeddingMap T y slow := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourLift slow (f v)
  have hG : G.transpose = G := Matrix.diagonal_transpose _
  have hfull := witnessMovingFastIntegration_eq_fullMode F z p (ExteriorAlgebra.map f X)
  change witnessMovingIntegration T y F z X =
    ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW slow out)
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y) X')
  rw [show witnessMovingIntegration T y F z X = firstStepGaussianConvolutionPartial n k G
    (ExteriorAlgebra.map whole (ExteriorAlgebra.map f X)) from hfull]
  rw [firstStepGaussianConvolutionPartial_eq_external G hG,
    ← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, hsplit, ← h]
  exact witnessMoving_spatialFastFunctional_eq F z y _ X'

end

end TiltedIsing.Impl.Transfer

end
