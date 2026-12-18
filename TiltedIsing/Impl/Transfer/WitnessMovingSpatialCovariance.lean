-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTorusFourier
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialInsertion
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # The matched fast functional in the original signed site coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical Grassmann Lozenge RG
open scoped BigOperators

/-- The site pairing of the matched diagonal retains one reciprocal volume
factor and the white generator's gauge (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessMovingFastSitePairing_eq
    {T : RGTorusShape} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let black := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y)
        (blackVector (torusFirstStepBlackModeIndex T b)))).1
    let white := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y)
        (whiteVector (torusFirstStepWhiteModeIndex T w)))).2
    let g := fun i => movingFastCovarianceSymbol (sourceFastSetup F z)
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i))
    (∑ i, black i * g i * white i) =
      torusFirstStepModeGauge y * witnessMovingFastQuotient F z y (w - b) := by
  intro n black white
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let I := torusFirstStepCharacterModeIndex T
  have hn : Fintype.card Q = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hB (η : AddChar Q ℂ) : black (I η) = (n : ℂ)⁻¹ * η b := by
    dsimp only [I, black]
    rw [torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient]
    unfold torusFirstTreesSpatialFourierCoefficient torusFirstTreesBlackOccurrenceSpatialKernel
    change ((Fintype.card Q : ℂ)⁻¹ * ∑ z : Q,
      η z * if torusFirstStepBlackModeIndex T z = torusFirstStepBlackModeIndex T b
        then 1 else 0) = _
    rw [hn]
    congr 1
    calc
      _ = ∑ z : Q, if z = b then η z else 0 := by simp [mul_ite]
      _ = _ := Fintype.sum_ite_eq' b (fun z => η z)
  have hW (η : AddChar Q ℂ) :
      white (I η) = torusFirstStepModeGauge y * η (-w) := by
    dsimp only [I, white]
    rw [torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient,
      torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
    unfold torusFirstTreesWhiteOccurrenceSpatialKernel
    simp [mul_ite]
  have hb (i : Fin n) : black i = (n : ℂ)⁻¹ * I.symm i b := by
    simpa only [I.apply_symm_apply] using hB (I.symm i)
  have hw (i : Fin n) : white i = torusFirstStepModeGauge y * I.symm i (-w) := by
    simpa only [I.apply_symm_apply] using hW (I.symm i)
  unfold witnessMovingFastQuotient
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, hw, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- The two-sided Fourier pullback of the actual matched diagonal. -/
theorem witnessMovingFastSiteCovariance_pullback
    {T : RGTorusShape} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let B (i : Fin n) := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y) (blackVector i))).1
    let W (j : Fin n) := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y) (whiteVector j))).2
    let g := fun i => movingFastCovarianceSymbol (sourceFastSetup F z)
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i))
    (Matrix.of fun i j => ∑ a, ∑ b, B i a * Matrix.diagonal g a b * W j b) =
      (Matrix.of fun i j => torusFirstStepModeGauge y *
        witnessMovingFastQuotient F z y
          ((torusFirstStepWhiteModeIndex T).symm j - (torusFirstStepBlackModeIndex T).symm i)) := by
  intro n B W g
  ext i j
  simp only [Matrix.of_apply]
  have hp := witnessMovingFastSitePairing_eq F z y
    ((torusFirstStepBlackModeIndex T).symm i) ((torusFirstStepWhiteModeIndex T).symm j)
  dsimp only at hp
  simp only [Equiv.apply_symm_apply] at hp
  rw [← hp]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [Matrix.diagonal_apply_eq]
  · intro b _ hba
    rw [Matrix.diagonal_apply_ne _ hba.symm, mul_zero, zero_mul]
  · simp

/-- The matched covariance in the signed physical patch convention, with
white sites as rows and black sites as columns. -/
noncomputable def witnessMovingPhysicalSiteCovariance
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  Matrix.of fun i j =>
    let ix := rgBerezinCoordinateIndex T
    torusFirstStepModeGauge y * witnessMovingFastQuotient F z y
      (torusFirstStepModeQuotientEquiv T (ix i - ix j))

/-- The matched fast expectation in signed physical coordinates, with
arbitrary linear substitution on the external fields. This is the fast
part of the first integration of a witness (Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMoving_spatialFastFunctional_eq {T : RGTorusShape} {d k : ℕ}
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (S : GeneratorSpace d →ₗ[ℂ] GeneratorSpace k)
    (X : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let g := fun i : Fin n => movingFastCovarianceSymbol (sourceFastSetup F z)
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i))
    let Fmap := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    let P := torusFirstStepSignedColourSwap (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
    externalCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.map ((Fmap.comp P).prodMap S) X) =
      ExteriorAlgebra.map S (externalCovarianceFunctional
        (witnessMovingPhysicalSiteCovariance T F z y) X) := by
  intro n g Fmap P
  let C := Matrix.diagonal g
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    torusFirstStepModeGauge y * witnessMovingFastQuotient F z y
      ((torusFirstStepWhiteModeIndex T).symm j - (torusFirstStepBlackModeIndex T).symm i)
  have hF : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map Fmap).toLinearMap =
      gaussianCovarianceFunctional H := by
    dsimp only [Fmap,C,H,g]
    rw [torusFirstStep_actualFourier_eq_linearGeneratorMap y,
      firstStepGaussianLinearFunctional_naturality,witnessMovingFastSiteCovariance_pullback]
  have hH : H.transpose = witnessMovingPhysicalSiteCovariance T F z y := by
    ext i j
    simp only [H,Matrix.transpose_apply,Matrix.of_apply,witnessMovingPhysicalSiteCovariance]
    have h := torusFirstStep_actualPairDisplacement
      (rgBerezinCoordinateIndex T j) (rgBerezinCoordinateIndex T i)
    simp only [Equiv.symm_apply_apply] at h
    rw [h]
  have hFP : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map (Fmap.comp P)).toLinearMap =
      gaussianCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y) := by
    rw [← ExteriorAlgebra.map_comp_map]
    change ((gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map Fmap).toLinearMap).comp
      (ExteriorAlgebra.map P).toLinearMap = _
    rw [hF,torusFirstStep_signedColourSwap_covariance,hH]
  let J := (Fmap.comp P).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let E := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap S
  have he : (Fmap.comp P).prodMap S = E.comp J := rfl
  rw [he,← ExteriorAlgebra.map_comp_map,AlgHom.comp_apply]
  rw [show externalCovarianceFunctional C
      (ExteriorAlgebra.map E (ExteriorAlgebra.map J X)) = ExteriorAlgebra.map S
        (externalCovarianceFunctional C (ExteriorAlgebra.map J X)) from
      LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C S) _]
  exact congrArg (ExteriorAlgebra.map S) (LinearMap.congr_fun
    (torusFirstStep_fastFunctional_naturality_of_fast C _ (Fmap.comp P) hFP) X)

end TiltedIsing.Impl.Transfer

end
