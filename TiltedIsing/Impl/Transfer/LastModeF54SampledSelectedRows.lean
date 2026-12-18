-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeRealized
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactScaledFastRows
public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
import all TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # A scaled row reserve on the selected physical first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators

/-- A common upper bound on the exterior-to-outer scale ratio gives a
single normalized fast-row exponent, chosen before the physical first
step. The same covariance kernel is bounded for every weight, chart
parameter and restricted neighbor combination (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosSampledNormalization_fastEnvelope_uniform_scaled
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (support : ℝ) (hSupport : 0 < support) :
    ∃ η > 0, ∀ {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound),
      S.constants.scale ≤ support * S.s.val →
      ∃ (Cfast M : ℝ) (row : HexCoord → ℝ), 0 < Cfast ∧ 0 < M ∧
        (∀ x, 0 ≤ row x) ∧
        Summable (fun x => firstIntegrationTreeSpatialWeight (η * Real.sqrt S.s.val) x * row x) ∧
        (∑' x, firstIntegrationTreeSpatialWeight (η * Real.sqrt S.s.val) x * row x) ≤ M ∧
        ∀ w (z : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar),
          (∀ k, ‖movingFastCovarianceSymbol (sourceFastSetup (S.exactZero w).toFast z) k‖ ≤ Cfast) ∧
          (∀ x, ‖(S.family w).covariance.kernel z x‖ ≤ row x) ∧
          ∀ (J : Finset (Fin 3)) (u : Fin 3 → ℂ), (∀ r ∈ J, ‖u r‖ ≤ 1) →
            ∀ x, ‖∑ r ∈ J, u r * (S.family w).covariance.kernel z
              (fatPatternSymbolNeighbor x r)‖ ≤ row x := by
  obtain ⟨η, hη, henvelope⟩ := witnessMovingFastEnvelope_uniform_scaled W hW id support 3 1
    hSupport (by norm_num) one_pos (fun w n k => by
      have hn : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      simpa only [one_pow, mul_one] using
        (lastMode_kasteleynSymbol_iteratedFDeriv_le_three w.val.toLiquidHoneycombWeights n k).trans
          (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  refine ⟨η, hη, fun {cap extExponent extBound} S hscale => ?_⟩
  have hmatrix (w : W) : (dressedSourceChartControl (S.exactZero w).source).matrixBound ≤ support := by
    have h := (S.support_le w).trans hscale
    rw [S.s_eq w] at h
    have h := le_of_mul_le_mul_right h S.s.property
    unfold firstStepFamilyMovingSupportConstant at h
    exact (le_add_of_nonneg_right (dressedSourcePointEstimate (S.exactZero w).source).pointBound_pos.le).trans h
  obtain ⟨Cfast, M, row, hCfast, hM, hrow, hsum, hmass, h⟩ :=
    henvelope (fun w => (S.exactZero w).toFast) S.s.val S.s.property S.s_le_one
      (fun w => (congrArg Subtype.val (S.s_eq w)).ge) hmatrix S.chart_eq
  exact ⟨Cfast, M, row, hCfast, hM, hrow, hsum, hmass,
    fun w z => by simpa only [S.covariance_eq] using h w z⟩

/-- Update the first-step row estimates at a prescribed positive exponent.
The covariance, scale and exterior data are inherited verbatim. -/
@[expose] def firstStepFamilyWithFastEnvelope
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    {a mass : ℝ} (ha : 0 < a) (hmass : 0 < mass) (row : HexCoord → ℝ)
    (hrow : ∀ x, 0 ≤ row x) (hsum : Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x))
    (hbound : (∑' x, firstIntegrationTreeSpatialWeight a x * row x) ≤ mass)
    (hdom : ∀ z x, ‖D.covariance.kernel z x‖ ≤ row x)
    (hrestricted : ∀ z (J : Finset (Fin 3)) (u : Fin 3 → ℂ), (∀ r ∈ J, ‖u r‖ ≤ 1) →
      ∀ x, ‖∑ r ∈ J, u r * D.covariance.kernel z (fatPatternSymbolNeighbor x r)‖ ≤ row x) :
    FirstStepFamilyData ι
      { C with
        rowExponent := a
        rowExponent_pos := ha
        rowMass := mass
        rowMass_pos := hmass } where
  weights := D.weights
  covariance := D.covariance
  symbol_eq := D.symbol_eq
  externalMultiplier := D.externalMultiplier
  external_plateau := D.external_plateau
  externalKernel := D.externalKernel
  external_fourier := D.external_fourier
  externalInterior := D.externalInterior
  external_interior_fourier := D.external_interior_fourier
  external_neighbor := D.external_neighbor
  external_summable := D.external_summable
  external_mass := D.external_mass
  external_interior_summable := D.external_interior_summable
  external_interior_mass := D.external_interior_mass
  envelope := row
  envelope_nonneg := hrow
  envelope_summable := hsum
  envelope_mass := hbound
  ordinary_le := hdom
  restricted_le := hrestricted

/-- The signed ultraviolet input uses the same coefficients after a
first-step row reserve is installed. -/
theorem firstStepFamilyWithFastEnvelope_signedKernel_eq
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hb : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hb ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    {a mass : ℝ} (ha : 0 < a) (hmass : 0 < mass) (row : HexCoord → ℝ)
    (hrow : ∀ x, 0 ≤ row x) (hsum : Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x))
    (hbound : (∑' x, firstIntegrationTreeSpatialWeight a x * row x) ≤ mass)
    (hdom : ∀ z x, ‖D.covariance.kernel z x‖ ≤ row x)
    (hrestricted : ∀ z (J : Finset (Fin 3)) (u : Fin 3 → ℂ), (∀ r ∈ J, ‖u r‖ ≤ 1) →
      ∀ x, ‖∑ r ∈ J, u r * D.covariance.kernel z (fatPatternSymbolNeighbor x r)‖ ≤ row x)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ HexCoord) (z : ι) :
    movingFirstStepSignedKernel Q
      (firstStepFamilyWithFastEnvelope D ha hmass row hrow hsum hbound hdom hrestricted)
      L M c sites z = movingFirstStepSignedKernel Q D L M c sites z := by
  rfl

/-- Install a common row estimate in the selected normalization record.
The exact-zero family, cutoffs, scales and covariance are inherited from
the same physical first step. -/
@[expose] def HmsosSampledNormalizationFirstStep.withFastEnvelope
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    {a mass : ℝ} (ha : 0 < a) (hmass : 0 < mass) (row : HexCoord → ℝ)
    (hrow : ∀ x, 0 ≤ row x) (hsum : Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x))
    (hbound : (∑' x, firstIntegrationTreeSpatialWeight a x * row x) ≤ mass)
    (hdom : ∀ w z x, ‖(S.family w).covariance.kernel z x‖ ≤ row x)
    (hrestricted : ∀ w z (J : Finset (Fin 3)) (u : Fin 3 → ℂ), (∀ r ∈ J, ‖u r‖ ≤ 1) →
      ∀ x, ‖∑ r ∈ J, u r * (S.family w).covariance.kernel z (fatPatternSymbolNeighbor x r)‖ ≤ row x) :
    HmsosSampledNormalizationFirstStep W cap extExponent extBound :=
  let Cf : FirstStepFamilyConstants :=
    { S.constants with
      rowExponent := a
      rowExponent_pos := ha
      rowMass := mass
      rowMass_pos := hmass }
  { S with
    constants := Cf
    family := fun w => firstStepFamilyWithFastEnvelope (S.family w) ha hmass row hrow hsum
      hbound (hdom w) (hrestricted w)
    weights_eq := S.weights_eq
    covariance_eq := S.covariance_eq
    exterior_eq := S.exterior_eq }

/-- Replacing the row estimates preserves the realization of the same
sampled member, including its compensated action and ultraviolet scalar.
In particular this change can be made before the all-output comparison
without transporting the chart or the history. -/
theorem lastMode_realizedSampledMemberAt_withFastEnvelope_iff
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ A.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    {E : DressedDispersionSourceExactZeroFamily} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C)
    (MP : CoefficientRgMatchedFlowParameters) (s : ℝ) (sites : ℕ ≃ HexCoord)
    (M : LastModeSampledNormalizationMember E)
    {a mass : ℝ} (ha : 0 < a) (hmass : 0 < mass) (row : HexCoord → ℝ)
    (hrow : ∀ x, 0 ≤ row x) (hsum : Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x))
    (hbound : (∑' x, firstIntegrationTreeSpatialWeight a x * row x) ≤ mass)
    (hdom : ∀ z x, ‖D.covariance.kernel z x‖ ≤ row x)
    (hrestricted : ∀ z (J : Finset (Fin 3)) (u : Fin 3 → ℂ), (∀ r ∈ J, ‖u r‖ ≤ 1) →
      ∀ x, ‖∑ r ∈ J, u r * D.covariance.kernel z (fatPatternSymbolNeighbor x r)‖ ≤ row x) :
    LastModeRealizedSampledMemberAt hβ hξ
      (firstStepFamilyWithFastEnvelope D ha hmass row hrow hsum hbound hdom hrestricted) MP s sites M ↔
      LastModeRealizedSampledMemberAt hβ hξ D MP s sites M := by
  rfl

/-- A common normalized row exponent can be installed on the selected
first step. At every temperature, eligible weight and displayed symbol,
the prepared sampled-dispersion predicate has the same witnesses. -/
theorem hmsosSampledNormalization_firstStep_withScaledFastRows
    [LinearOrder FieldOccurrence]
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (support : ℝ) (hSupport : 0 < support) :
    ∃ η > 0, ∀ {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound),
      S.constants.scale ≤ support * S.s.val →
      ∃ S' : HmsosSampledNormalizationFirstStep W cap extExponent extBound,
        S'.s = S.s ∧ S'.b = S.b ∧ S'.constants.scale = S.constants.scale ∧
        S'.constants.externalExponent = S.constants.externalExponent ∧
        S'.constants.rowExponent = η * Real.sqrt S.s.val ∧
        ∀ {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
          (MP : CoefficientRgMatchedFlowParameters)
          {β : ℝ} (hb : β ∈ ((FH K hK).slice 0).betaRange)
          {ξ : ℝ × ℝ} (hξ : ξ ∈ (FH K hK).parameterRange)
          (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
          HmsosPreparedSampledDispersionAt S' MP hb hξ w P ↔
            HmsosPreparedSampledDispersionAt S MP hb hξ w P := by
  obtain ⟨η, hη, envelope⟩ := hmsosSampledNormalization_fastEnvelope_uniform_scaled W hW support hSupport
  refine ⟨η, hη, fun S hscale => ?_⟩
  obtain ⟨_, mass, row, _, hmass, hrow, hsum, hbound, hdom⟩ := envelope S hscale
  let S' := S.withFastEnvelope (mul_pos hη (Real.sqrt_pos.2 S.s.property)) hmass row hrow hsum hbound
    (fun w z => (hdom w z).2.1) (fun w z => (hdom w z).2.2)
  refine ⟨S', rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro K hK MP β hb ξ hξ w P
  rfl

end TiltedIsing.Impl.Transfer
