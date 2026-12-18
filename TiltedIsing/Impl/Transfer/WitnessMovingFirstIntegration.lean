-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingCutoffRange
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegration
import TiltedIsing.Impl.RG.TorusFirstStepFastCarrierRestriction
import Mathlib.Tactic

/-! # Exact finite torus integration at the matched moving cutoff -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Lozenge.TorusPatterns

/-- The matched cutoff, evaluated at the actual torus Berezin momenta
(eq. (5.21) [`eq:physical-dispersion`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
noncomputable def witnessMovingModeCutoff (T : RGTorusShape) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) : ℝ :=
  physicalDispersionCutoff P
    (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i))

/-- The compensating multiplier on the chart active at a retained momentum. -/
noncomputable def witnessMovingCompensatingJet (P : PhysicalDispersionSetup)
    (p : ℝ × ℝ) : ℂ :=
  let q₀ := physicalTorusChartDifference p (physicalDispersionPointCoordinates P 0)
  let q₁ := physicalTorusChartDifference p (physicalDispersionPointCoordinates P 1)
  if physicalDispersionAdaptedCutoff P q₀ = 0 then
    physicalDispersionJetMinus P q₁
  else physicalDispersionJetPlus P q₀

/-- At a retained mode the dispersion difference is the cutoff times the
unique active chart jet. Both sides vanish on omitted modes (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem witnessMovingCompensatingJet_factorization (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (p : ℝ × ℝ) :
    let P := sourceFastSetup F z
    P.mu p - physicalDressedDispersion P p =
      (physicalDispersionCutoff P p : ℂ) * witnessMovingCompensatingJet P p := by
  dsimp only
  let P := sourceFastSetup F z
  let q₀ := physicalTorusChartDifference p (physicalDispersionPointCoordinates P 0)
  let q₁ := physicalTorusChartDifference p (physicalDispersionPointCoordinates P 1)
  let a := physicalDispersionAdaptedCutoff P q₀
  let b := physicalDispersionAdaptedCutoff P q₁
  change P.mu p - (P.mu p - (a : ℂ) * physicalDispersionJetPlus P q₀ -
    (b : ℂ) * physicalDispersionJetMinus P q₁) =
    ((a + b : ℝ) : ℂ) * (if a = 0 then physicalDispersionJetMinus P q₁
      else physicalDispersionJetPlus P q₀)
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha]
  · have hb : b = 0 := (witnessMovingCutoff_chartDisjoint F z p).resolve_left ha
    simp [ha, hb]

/-- The Gaussian split at the actual moving cutoff, followed by reorganizing
the slow quadratic action. The polynomial is arbitrary so this identity
applies to both the zero-source and marked polynomial. Singular slow symbols
are included (the proof of Lemma 5.27 [`lem:moving-first-integration`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingFirstIntegration_gaussian
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {n : ℕ} (p : Fin n → ℝ × ℝ) (X : Algebra n) :
    let P := sourceFastSetup F z
    let χ := physicalDispersionCutoff P ∘ p
    let μ := P.mu ∘ p
    let D := physicalDressedDispersion P ∘ p
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    let jet := fun j : Fin k =>
      let i := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j
      witnessMovingCompensatingJet P (p i)
    berezin n (X * bilinearExp n (Matrix.diagonal μ)) =
      firstStepConvolutionNormalization μ χ *
      berezin k ((firstStepGaussianConvolutionPartial _ _
        (firstStepConvolutionFastCovariance μ χ) (firstStepConvolutionSubstitution χ X) *
          bilinearExp k (movingSlowJetKernel jet)) *
        bilinearExp k (firstStepConvolutionSlowKernel D χ)) := by
  dsimp only
  let P := sourceFastSetup F z
  let χ := physicalDispersionCutoff P ∘ p
  let μ := P.mu ∘ p
  let D := physicalDressedDispersion P ∘ p
  let k := Fintype.card (FirstStepConvolutionSlow χ)
  let jMode := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm
  let jet := fun j : Fin k => witnessMovingCompensatingJet P (p (jMode j))
  let G := firstStepGaussianConvolutionPartial _ _
    (firstStepConvolutionFastCovariance μ χ) (firstStepConvolutionSubstitution χ X)
  have hχ (i : Fin n) : χ i ∈ Set.Icc (0 : ℝ) 1 := witnessMovingCutoff_mem_Icc F z _
  have hμ (i : Fin n) (hi : χ i < 1) : μ i ≠ 0 := by
    intro hzero
    have h := movingFirstIntegration_fastCovariance_fullMultiplierIdentity F z (p i)
    change μ i * _ = 1 - (χ i : ℂ) at h
    rw [hzero, zero_mul, eq_comm, sub_eq_zero] at h
    exact (ne_of_lt hi) (by exact_mod_cast h.symm)
  have hgauss := firstStepConvolution_gaussian μ χ hχ hμ X
  change _ = firstStepConvolutionNormalization μ χ *
    berezin k (G * bilinearExp k (firstStepConvolutionSlowKernel μ χ)) at hgauss
  have hslow := movingSlowGaussian_unnormalized_reorganization
    (fun j => μ (jMode j)) (fun j => D (jMode j))
    (fun j => (χ (jMode j) : ℂ)) jet
    (fun j => by exact_mod_cast (ne_of_gt (jMode j).property))
    (fun j => witnessMovingCompensatingJet_factorization F z _) G
  change berezin k (G * bilinearExp k (firstStepConvolutionSlowKernel μ χ)) =
    berezin k ((G * bilinearExp k (movingSlowJetKernel jet)) *
      bilinearExp k (firstStepConvolutionSlowKernel D χ)) at hslow
  rw [hgauss, hslow]

/-- In the retained fast block the moving covariance is evaluated with the
bare symbol. At omitted fast modes its full multiplier has the zero extension. -/
theorem witnessMovingFastCovariance_diagonal (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {n : ℕ} (p : Fin n → ℝ × ℝ) :
    let P := sourceFastSetup F z
    let χ := physicalDispersionCutoff P ∘ p
    firstStepConvolutionFastCovariance (P.mu ∘ p) χ = Matrix.diagonal (fun j =>
      let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
      movingFastCovarianceSymbol P (p i)) := by
  dsimp only
  unfold firstStepConvolutionFastCovariance
  congr 1
  funext j
  simp only [Function.comp_apply, movingFastCovarianceSymbol, Complex.ofReal_sub,
    Complex.ofReal_one]
  split <;> simp_all

/-- The retained fast expectation equals the whole-mode expectation with the
sampled moving covariance. The omitted fast rows vanish exactly; the slow
projection is unchanged (the proof of Lemma 5.27 [`lem:moving-first-integration`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingFastIntegration_eq_fullMode (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {n : ℕ} (p : Fin n → ℝ × ℝ) (X : Algebra n) :
    let P := sourceFastSetup F z
    let χ := physicalDispersionCutoff P ∘ p
    let g := movingFastCovarianceSymbol P ∘ p
    let m := Fintype.card (FirstStepConvolutionFast χ)
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    let s : Fin k ↪ Fin n :=
      (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm.toEmbedding.trans
        (Function.Embedding.subtype _)
    let E := torusFirstStepGeneratorColorEquiv
    let L := torusFirstTreesColorConvolutionLift s
    let whole := (E (n+k)).symm.toLinearMap.comp ((L.prodMap L).comp (E n).toLinearMap)
    firstStepGaussianConvolutionPartial m k (firstStepConvolutionFastCovariance (P.mu ∘ p) χ)
        (firstStepConvolutionSubstitution χ X) =
      firstStepGaussianConvolutionPartial n k (Matrix.diagonal g) (ExteriorAlgebra.map whole X) := by
  dsimp only
  let P := sourceFastSetup F z
  let χ := physicalDispersionCutoff P ∘ p
  let g := movingFastCovarianceSymbol P ∘ p
  have hzero (i : Fin n) (hi : 1 ≤ χ i) : g i = 0 := by
    have hχ : χ i = 1 := le_antisymm (witnessMovingCutoff_mem_Icc F z (p i)).2 hi
    change movingFastCovarianceSymbol P (p i) = 0
    by_cases h : P.mu (p i) = 0
    · simp [movingFastCovarianceSymbol,h]
    · rw [movingFastCovariance_sourceFormula P (p i) h]
      change (1-(χ i : ℂ))/P.mu (p i) = 0
      simp [hχ]
  rw [witnessMovingFastCovariance_diagonal F z p]
  exact firstStep_fastConvolution_restrict χ g hzero X

/-- The Fourier image of the actual twisted site integral at the matched cutoff.
The hypothesis identifies the family’s bare operator with the liquid Kasteleyn
operator, as proved by the original-model family construction. -/
theorem witnessMovingFirstIntegration_berezin_of_bareSymbol
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol w) (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let P := sourceFastSetup F z
    let p := fun i => torusFirstStepActualModeMomentum y
      ((torusFirstStepCharacterModeIndex T).symm i)
    let χ := witnessMovingModeCutoff T y P
    let μ := P.mu ∘ p
    let D := physicalDressedDispersion P ∘ p
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    let jet := fun j : Fin k => witnessMovingCompensatingJet P
      (p ((Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j))
    let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (X * bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (rgBerezinTorusKernel w y)) =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization μ χ) *
      berezin k ((firstStepGaussianConvolutionPartial _ _
        (firstStepConvolutionFastCovariance μ χ)
        (firstStepConvolutionSubstitution χ (ExteriorAlgebra.map f X)) *
          bilinearExp k (movingSlowJetKernel jet)) *
        bilinearExp k (firstStepConvolutionSlowKernel D χ)) := by
  dsimp only
  let P := sourceFastSetup F z
  let p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℝ × ℝ := fun i => torusFirstStepActualModeMomentum y
    ((torusFirstStepCharacterModeIndex T).symm i)
  let μ := P.mu ∘ p
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  have hdiag : (fun i => rgBerezinModeSymbol w y
      ((torusFirstStepCharacterModeIndex T).symm i)) = μ := by
    funext i
    rw [rgBerezinModeSymbol_eq_kasteleyn w y hy hy₁ hy₂]
    exact (congrFun hw (p i)).symm
  have hmode : berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
      (ExteriorAlgebra.map f X * bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (Matrix.diagonal μ)) =
      torusFirstStepConvolutionFourierJacobian T y *
        berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (X * bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (rgBerezinTorusKernel w y)) := by
    have h := diracBerezin_map_linear f (X * bilinearExp _ (rgBerezinTorusKernel w y))
    have hexp : bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (Matrix.diagonal μ) =
        IsNilpotent.exp (bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (Matrix.diagonal μ)) := by
      simpa using witness_map_bilinearExp (AlgHom.id ℂ (Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))) (Matrix.diagonal μ)
    rw [map_mul, witness_map_bilinearExp,
      torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal, hdiag,
      LinearMap.det_toMatrix] at h
    rw [hexp]
    exact h
  have h := witnessMovingFirstIntegration_gaussian F z p (ExteriorAlgebra.map f X)
  dsimp only at h
  rw [hmode] at h
  have hJ : torusFirstStepConvolutionFourierJacobian T y ≠ 0 := by
    rw [torusFirstStepConvolutionFourierJacobian, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  apply mul_left_cancel₀ hJ
  rw [h, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul]
  rfl

/-- Statement for the exact marked integration in Proposition 5.46 [`prop:witness-first-integration`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]. The witness polynomial at the distinguished vertex and
threshold is the merged polynomial of the source, multiplied by precisely
the zero-source interaction. The retained slow kernel is dressed by the
fixed matched parameters. The compensating jet and both normalization
factors are common to the marked and zero-source terms. Every unit twist
and every support in the marked envelope are allowed. This identity is
the algebraic part of the proposition. -/
theorem witnessInsertionBerezin_eq_movingFirstIntegration_of_bareSymbol
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds A)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    (T : RGTorusShape) (hT : T ∈ A.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol w) :
    let P := sourceFastSetup F z
    let p := fun i => torusFirstStepActualModeMomentum y
      ((torusFirstStepCharacterModeIndex T).symm i)
    let χ := witnessMovingModeCutoff T y P
    let μ := P.mu ∘ p
    let D := physicalDressedDispersion P ∘ p
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    let jet := fun j : Fin k => witnessMovingCompensatingJet P
      (p ((Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j))
    let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    let X := overlappingWitnessInsertionPolynomialEnv A marked β hβ ξ hξ T hT x s hs w y *
      IsNilpotent.exp (torusFirstStepRGInsertion A β ξ T hT w y (fun _ => 0))
    witnessInsertionBerezin A marked β hβ ξ hξ T hT x s hs w y =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization μ χ) *
      berezin k ((firstStepGaussianConvolutionPartial _ _
        (firstStepConvolutionFastCovariance μ χ)
        (firstStepConvolutionSubstitution χ (ExteriorAlgebra.map f X)) *
          bilinearExp k (movingSlowJetKernel jet)) *
        bilinearExp k (firstStepConvolutionSlowKernel D χ)) := by
  dsimp only
  unfold witnessInsertionBerezin
  rw [witnessExponent_exp_split, ← mul_assoc]
  exact witnessMovingFirstIntegration_berezin_of_bareSymbol T y hy.1 hy.2.1 hy.2.2 w F z hw _

end TiltedIsing.Impl.Transfer

