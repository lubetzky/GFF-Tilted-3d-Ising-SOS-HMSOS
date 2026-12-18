-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingQuotient
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.Tactic

/-! # Exact readout and last-mode comparison for one matched insertion -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Lozenge Dimers Grassmann RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- The retained-mode algebra of the matched first integration. -/
abbrev WitnessMovingRetainedAlgebra (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :=
  Algebra (Fintype.card (FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z))))

/-- Evaluate the retained polynomial with the compensating jet and dressed slow symbol.
The normalization is the original Fourier Jacobian and fast determinant of the split. -/
def witnessMovingRetainedReadout (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (X : WitnessMovingRetainedAlgebra T y F z) : ℂ :=
  let P := sourceFastSetup F z
  let p := fun i => torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
  let χ := witnessMovingModeCutoff T y P
  let k := Fintype.card (FirstStepConvolutionSlow χ)
  let jet := fun j : Fin k => witnessMovingCompensatingJet P
    (p ((Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j))
  ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ * firstStepConvolutionNormalization (P.mu ∘ p) χ) *
    berezin k ((X * bilinearExp k (movingSlowJetKernel jet)) *
      bilinearExp k (firstStepConvolutionSlowKernel (physicalDressedDispersion P ∘ p) χ))

/-- Insert a normalized polynomial into the exact matched zero-source readout.
At Q = 1 this is the evaluation of the zero-source polynomial itself. -/
def witnessMovingUnnormalizedInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (Q : WitnessMovingRetainedAlgebra T y F z) : ℂ :=
  witnessMovingRetainedReadout T y F z
    (witnessMovingIntegration T y F z
      (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y (fun _ => 0))) * Q)

set_option backward.isDefEq.respectTransparency false in
/-- The zero-source value used by the insertion is the actual torus Berezin partition function. -/
theorem witnessMovingUnnormalizedInsertion_one_eq_of_bareSymbol
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol w) :
    witnessMovingUnnormalizedInsertion D β ξ T hT w y F z 1 =
      rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0) := by
  rw [torusFirstStep_rgBerezin_actual_freeInteraction_factorization]
  unfold witnessMovingUnnormalizedInsertion
  rw [mul_one]
  exact (witnessMovingFirstIntegration_berezin_of_bareSymbol T y hy.1 hy.2.1 hy.2.2 w F z hw _).symm

/-- The anchored norm and colour balance refer to the unit-weight spatial representative
on the actual moving retained carrier (Lemma 5.47 [`lem:one-insertion-rg`]). -/
def HasBalancedMovingInsertionRepresentative {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : WitnessMovingRetainedAlgebra T y F z) (q : ℝ) : Prop :=
  ∃ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (K : Algebra d),
    ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y (1 / Real.sqrt cut.cutoff.d.1)
      (Real.sqrt cut.cutoff.d.1) (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out) K = Q ∧
    SpatialKernelColourBalanced out K ∧ singleInsertionNorm out a c x K ≤ q

/-- The once-linearized flow of a localized endpoint has the same scalar multiplier
and causal memory matrices as the matched flow (Proposition 5.31 [`prop:source-flow-bound`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
def WitnessEndpointAffineFlowBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ζ : ℕ → ℂ) (memory : ℕ → ℕ → E →L[ℂ] E) (Γ force : ℕ → E)
    (scalar : ℕ → ℂ) (η C q : ℝ) : Prop :=
  ‖Γ 0‖ ≤ C * q ∧ ∀ j : ℕ,
    Γ (j + 1) = ζ j • Γ j + (∑ k ∈ Finset.range (j + 1), memory j k (Γ k)) + force j ∧
    ‖force j‖ ≤ C * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) ∧
    ‖Γ j‖ ≤ C * q * (2 : ℝ) ^ (η * j) ∧
    ‖scalar j‖ ≤ C * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)

set_option backward.isDefEq.respectTransparency false in
/-- The exact witness Berezin coefficient is the readout of the normalized
moving insertion. The zero-source factor and compensating term come from the
same integration used at Q = 1 (Proposition 5.46 [`prop:witness-first-integration`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingUnnormalizedInsertion_eq_witnessBerezin_of_plateau_and_unit
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (c : ℝ) (hc : c ≠ 0)
    (hw : (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights) {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1)
    (hunit : IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    let Q := ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out)
        (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out)
    witnessMovingUnnormalizedInsertion D β ξ T hT cut.cutoff.weights y F z Q =
      witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y := by
  intro Q
  let U := torusFirstStepRGInsertion D β ξ T hT cut.cutoff.weights y (fun _ => 0)
  let B := overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y
  let G₀ := witnessMovingIntegration T y F z (IsNilpotent.exp U)
  let G₁ := witnessMovingIntegration T y F z (B * IsNilpotent.exp U)
  have hQ : Ring.inverse G₀ * G₁ = Q := by
    simpa only [one_mul, Q] using witnessMovingQuotient_eq_unitSpatialOutput_of_plateau_and_unit
      D marked β hβ ξ hξ T hT x s hs F z cut y c hc out hplateau hunit
  have hG₀ : IsUnit G₀ := by
    let slow := witnessMovingRetainedEmbedding T y (sourceFastSetup F z)
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let J := ExteriorAlgebra.map (witnessSpatialFastSlowEmbeddingMap y rB rW slow out)
    let H := ExteriorAlgebra.map (witnessSiteFastSlowEmbeddingMap T y slow)
    let Z := witnessSpatialInteraction D β ξ hT cut y c out
    have hp := witnessMovingRetained_externalPlateau_of_periodicPlateau T cut y
      (sourceFastSetup F z) hplateau
    have hJ := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) J
      J.toLinearMap.continuous_of_finiteDimensional Z (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top Z 0)
    have hH := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) H
      H.toLinearMap.continuous_of_finiteDimensional U (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top U 0)
    have hU : NormedSpace.exp U = IsNilpotent.exp U := by
      obtain ⟨k, hk⟩ := torusFirstStep_rgInsertion_isNilpotent D β ξ hT cut.cutoff.weights y (fun _ => 0)
      change U ^ k = 0 at hk
      rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
      exact tsum_eq_sum (s := Finset.range k) (fun j hj => by
        have hkj : k ≤ j := by simpa using hj
        simp [pow_eq_zero_of_le hkj hk])
    have he : J (NormedSpace.exp Z) = H (IsNilpotent.exp U) := by
      rw [hJ, show J Z = H U from witnessSpatialInteraction_map_toEmbedding_of_plateau
        D β ξ hT cut y c hc out slow hp, ← hH, hU]
    unfold G₀
    rw [witnessMovingIntegration_eq_map_of_spatial F z y rB rW out _ _ he]
    exact hunit.map _
  change witnessMovingRetainedReadout T y F z (G₀ * Q) = _
  rw [← hQ, ← mul_assoc, Ring.mul_inverse_cancel _ hG₀, one_mul]
  exact (witnessInsertionBerezin_eq_movingFirstIntegration_of_bareSymbol D marked β hβ ξ hξ T hT
    x s hs cut.cutoff.weights y hy F z hw).symm

private theorem movingLastModeBasisMass_nonneg : 0 ≤ witnessLastModeBasisMass :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_norm_le_algebraMass (R : Algebra 2) :
    ‖R‖ ≤ witnessLastModeBasisMass * witnessLastModeAlgebraMass R := by
  have hR : (∑ U, (monomialBasis 2).coord U R • monomialBasis 2 U) = R :=
    (monomialBasis 2).sum_repr R
  calc
    ‖R‖ = ‖∑ U, (monomialBasis 2).coord U R • monomialBasis 2 U‖ := by rw [hR]
    _ ≤ ∑ U, ‖(monomialBasis 2).coord U R‖ * ‖monomialBasis 2 U‖ := by
      simpa only [norm_smul] using
        (norm_sum_le (Finset.univ : Finset (Finset (Fin 4)))
          (fun U => (monomialBasis 2).coord U R • monomialBasis 2 U))
    _ ≤ ∑ U, witnessLastModeBasisMass * ‖(monomialBasis 2).coord U R‖ := by
      refine Finset.sum_le_sum fun U _ => ?_
      rw [mul_comm ‖(monomialBasis 2).coord U R‖]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun V _ => norm_nonneg (monomialBasis 2 V)) (Finset.mem_univ U))
        (norm_nonneg _)
    _ = _ := by rw [witnessLastModeAlgebraMass, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_exp_norm_le (H : Algebra 2) (M : ℝ) (hM : ‖H‖ ≤ M) :
    ‖NormedSpace.exp H‖ ≤ Real.exp M := by
  have hHexp := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Algebra 2)) H
  have hMexp := congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := ℝ)) M
  rw [hHexp, Real.exp_eq_exp_ℝ, hMexp]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) H)).trans ?_
  apply (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) H).tsum_le_tsum _
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) M)
  intro j
  simp only [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le H j).trans
    (pow_le_pow_left₀ (norm_nonneg H) hM _)) (by positivity)

set_option backward.isDefEq.respectTransparency false in
/-- The matched one-insertion estimate conditional on the endpoint flow and last-mode formula.
The endpoint flow uses the causal memory recursion. The prefactor and action in the
marked formula are those of the same zero-source readout (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessMovingInsertionCoefficient_le_of_endpointFlow_and_torusLastMode
    {Ξ : Type} [TopologicalSpace Ξ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (Q : WitnessMovingRetainedAlgebra T y F z) {Δ : ℂ} {ρ : ℝ}
    (data : WitnessLastModeZeroSource T y (rgDressedFourierDispersion (sourceFastSetup F z)) Δ
      (witnessMovingUnnormalizedInsertion D β ξ T hT cut.cutoff.weights y F z 1) ρ)
    (ζ : ℕ → ℂ) (memory : ℕ → ℕ → E →L[ℂ] E)
    (Γ force : ℕ → E) (scalar : ℕ → ℂ) (η Cflow : ℝ)
    (q κ Cmark Cdet M : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hCmark : 0 ≤ Cmark) (hCdet : 0 < Cdet) (hH : ‖data.action‖ ≤ M)
    (hdet :
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgDressedFourierDispersion (sourceFastSetup F z)) data.plusMode data.minusMode
      let scale := ((T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure (rgDressedFourierDispersion (sourceFastSetup F z))))
      Cdet⁻¹ * scale ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * scale)
    (hFlow : WitnessEndpointAffineFlowBounds ζ memory Γ force scalar η Cflow q)
    (hLast : WitnessEndpointAffineFlowBounds ζ memory Γ force scalar η Cflow q →
      ∃ Cq : ℂ, ∃ Rq : Algebra 2,
        (witnessMovingUnnormalizedInsertion D β ξ T hT cut.cutoff.weights y F z Q) = data.prefactor * berezin 2 (NormedSpace.exp data.action *
          (algebraMap ℂ (Algebra 2) Cq + Rq)) ∧
        ‖Cq‖ ≤ Cmark * q ∧ witnessLastModeAlgebraMass Rq ≤ Cmark * q * (T.scale : ℝ) ^ (-κ) ∧
        (∀ U : Finset (Fin 4), (monomialBasis 2).coord U Rq ≠ 0 → U.card = 2 ∨ U.card = 4)) :
    ‖(witnessMovingUnnormalizedInsertion D β ξ T hT cut.cutoff.weights y F z Q)‖ ≤ (Cdet * Real.exp ρ * ‖(berezin 2).toContinuousLinearMap‖ *
      Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark)) * q * rgDeletedDeterminantNormalization T (rgDressedFourierDispersion (sourceFastSetup F z)) Δ := by
  obtain ⟨Cq, Rq, heq, hCq, hRq, _⟩ := hLast hFlow
  have hP := (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
    hdet.1 hdet.2 data.prefactor_formula).2
  have hscale : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hscaleκ : (T.scale : ℝ) ^ (-κ) ≤ 1 := by
    rw [← Real.rpow_zero (T.scale : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hscale (by linarith)
  have hR : ‖Rq‖ ≤ witnessLastModeBasisMass * (Cmark * q) :=
    (lastMode_norm_le_algebraMass Rq).trans (mul_le_mul_of_nonneg_left
      (hRq.trans (mul_le_of_le_one_right (by positivity) hscaleκ)) movingLastModeBasisMass_nonneg)
  have hsum : ‖algebraMap ℂ (Algebra 2) Cq + Rq‖ ≤ ((1 + witnessLastModeBasisMass) * Cmark) * q := by
    refine (norm_add_le _ _).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
    calc
      ‖Cq‖ + ‖Rq‖ ≤ Cmark * q + witnessLastModeBasisMass * (Cmark * q) := add_le_add hCq hR
      _ = _ := by ring
  let B := (berezin 2).toContinuousLinearMap
  rw [heq, norm_mul]
  change ‖data.prefactor‖ * ‖B (NormedSpace.exp data.action *
    (algebraMap ℂ (Algebra 2) Cq + Rq))‖ ≤ _
  calc
    _ ≤ ‖data.prefactor‖ * (‖B‖ * (‖NormedSpace.exp data.action‖ *
        ‖algebraMap ℂ (Algebra 2) Cq + Rq‖)) := by
      exact mul_le_mul_of_nonneg_left
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _)
    _ ≤ (Cdet * Real.exp ρ * deletedDeterminantNormalization (rgTorusVolume T)
        (dispersionPressure (rgDressedFourierDispersion (sourceFastSetup F z))) Δ) * (‖B‖ * (Real.exp M * (((1 + witnessLastModeBasisMass) * Cmark) * q))) := by
      exact mul_le_mul hP
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (lastMode_exp_norm_le _ _ hH) hsum (norm_nonneg _) (Real.exp_nonneg _))
          (norm_nonneg _))
        (by have := movingLastModeBasisMass_nonneg; positivity)
        (mul_nonneg (mul_nonneg hCdet.le (Real.exp_nonneg _))
          (deletedDeterminantNormalization_pos _ _ _).le)
    _ = _ := by unfold rgDeletedDeterminantNormalization; ring

end

end TiltedIsing.Impl.Transfer
end
