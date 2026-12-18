-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridRetainedHistory
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteVacuum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridPeriodization
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # Finite retained histories with the sampled bulk counterterms -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The finite restart uses the prescribed local endpoint less the Taylor
jet of the untrimmed sampled bulk output. The physical finite interaction
itself is left in the finite history, including its finite-size defect. -/
@[expose] noncomputable def CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (j : ℕ) : JetKernel D.shell.p :=
  let s := infraredScale D.shell j
  let U := coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
    O.initialInteraction j
  (JetKernel.localize D.shell.p s (O.prescribedHistory.localCoefficients j)).add
    ((JetKernel.localize D.shell.p s (U.localReadout s)).smul (-1))

/-- The finite counterterm is the sum of two finite local jets. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection_finiteAt
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (j : ℕ) (κ' ρ' : ℝ) :
    (O.gridCorrection j).FiniteAt κ' ρ' (infraredScale D.shell j) := by
  unfold CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection
  exact (JetKernel.localize_finiteAt _ _ _ _ _).add
    ((JetKernel.localize_finiteAt _ _ _ _ _).smul (-1))
    (div_pos D.shell.dStar.property (by positivity)).le

/-- The chart conversion at zero turns the matched initial jet into the
identical polynomial in the finite counterterm. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection_zero_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) :
    O.gridCorrection 0 = JetKernel.zero D.shell.p := by
  obtain ⟨_, _, -, -, hV, -, -, -, -, hA, -⟩ := hO
  unfold CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection
  dsimp only [coefficientRgSampledIntegratedKernel]
  rw [hA, criticalOuterHistory_localize, ← hV]
  apply JetKernel.ext_value
  funext n a x
  have h := congrArg (fun K : JetKernel D.shell.p => K.value n a x)
    (sourceRGRemainder_eq_of_scales O.initialInteraction
      (show infraredScale D.shell 0 ≠ 0 from (div_pos D.shell.dStar.property (by positivity)).ne')
      (show infraredScale (criticalHalfCutoff D).shell 0 ≠ 0 from
        (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).ne'))
  simp only [sourceRGRemainder, JetKernel.add, JetKernel.smul] at h
  simp only [JetKernel.add, JetKernel.smul, JetKernel.zero]
  linear_combination h

/-- The causal sampled shell is the physical outer-chart multiplier. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.normalizedShells_eq_gridMultiplier_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    ∀ j, O.normalizedShells j = fun w => jetWickAdaptedRunningMultiplier D j w
      (fun q => 1 + (R.z j : ℂ) * (adaptedInfraredCutoff D j q : ℂ))
      (R.Z (j - 1)) (1 + (R.z j : ℂ)) false := by
  intro R j
  obtain ⟨_, _, -, -, -, hH, -, -, hG, -, -⟩ := hO
  dsimp only [R]
  rw [hH, hG]
  exact criticalCausalShells_eq_outer D _ _ (ReferenceNormalizationRecursion.z_zero _)
    (ReferenceNormalizationRecursion.Z_zero _) false j

/-- The unnormalized moments keep any scalar already present in the
initial finite partition, with the same local corrections and field maps. -/
theorem finiteVolumeUnnormalizedPartitionHistory_smul_seed
    {d : ℕ} (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ : Algebra d) (v : ℂ) (j : ℕ) :
    finiteVolumeUnnormalizedPartitionHistory C ξ ψ A (v • Z₀) j =
      v • finiteVolumeUnnormalizedPartitionHistory C ξ ψ A Z₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [finiteVolumeUnnormalizedPartitionHistory, ih, smul_mul_assoc]
    unfold finiteVolumeShellMoment
    simp only [map_smul]

/-- The retained form of the moving ultraviolet log multiplied by the
physical compensating bilinear. The vacuum remains the ultraviolet vacuum.
The equality of retained polynomials fixes the compensation used in this
algebraic change of representation (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem finiteVolume_compensatedSeed_eq_of_retainedLog
    {d : ℕ} (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (U V : Algebra d) (K : Matrix (Fin d) (Fin d) ℂ) (v : ℂ)
    (hU : IsNilpotent U) (hV : IsNilpotent V)
    (hlog : ExteriorAlgebra.map P (U + bilinearForm d K) = ExteriorAlgebra.map P V) :
    ExteriorAlgebra.map P (v • (IsNilpotent.exp U * bilinearExp d K)) =
      v • ExteriorAlgebra.map P (IsNilpotent.exp V) := by
  have hK : IsNilpotent (bilinearForm d K) := ⟨_, bilinearForm_pow_eq_zero K⟩
  have hc := (bilinearForm_commute K U).symm
  rw [TiltedIsing.Impl.Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
    ← IsNilpotent.exp_add_of_commute hc hU hK, map_smul,
    IsNilpotent.map_exp (hc.isNilpotent_add hU hK), hlog,
    ← IsNilpotent.map_exp hV]

/-- Finite retained-class identity for an actual compensated seed with
its ultraviolet scalar. The seed equality is on the retained partition.
All shell counterterms are the sampled bulk counterterms and every finite
chart is propagated by finite integration. The signed connected and vacuum
series and the vacuum nonvanishing are the analytic inputs (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.retainedHistory_eq_of_seed_and_summable
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow) (hO : O.FlowIsCausal)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (cΓ : ℕ → ℝ) (hcΓ : ∀ j, 0 < cΓ j)
    (t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (O.prescribedHistory.normalization j)⁻¹)
    (Zuv : Algebra d) (vuv : ℂ) (U₀ : FiniteVolumeJetChart Γ)
    (hU₀ : FiniteVolumeJetChart.Balanced U₀) (last : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let s := infraredScale D.shell
    let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
    let g := O.normalizedShells
    let ζ := O.prescribedHistory.normalization
    let A j := (O.gridCorrection j).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j) hκ hρ (hs j)
      (O.gridCorrection_finiteAt j κ ρ)
    let U := finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀
    let P j := finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D j
      (finiteVolumeBBFGridMomentum Γ τ ∘ grid))
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let keep j := t j • P (j + 1)
    let T j := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j) (ζ j)
      (U j + A j)
    let vacuum j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (C j)
      (t j • LinearMap.id) (read j (U j + A j)) r)
    let seed := ExteriorAlgebra.map (P 0) (IsNilpotent.exp (read 0 U₀))
    let Y := finiteVolumeUnnormalizedPartitionHistory C (fun _ => LinearMap.id)
      keep (fun j => read j (A j)) seed
    let v j := grassmannScalarPart d (Y j)
    vuv ≠ 0 → ExteriorAlgebra.map (P 0) Zuv = vuv • seed →
    (∀ j < last, Summable (fun r => ‖T j r‖)) →
    (∀ j < last, Summable (fun r => ‖vacuum j r‖)) →
    (∀ j ≤ last, v j ≠ 0) →
    let phys := finiteVolumeUnnormalizedPartitionHistory C (fun _ => LinearMap.id)
      keep (fun j => read j (A j)) (ExteriorAlgebra.map (P 0) Zuv)
    ∀ j ≤ last,
      let normalized := (grassmannScalarPart d (phys j))⁻¹ • phys j
      (Quotient.mk _ (finiteVolumeConnectedInteraction normalized) : FiniteVolumeModeClass (P j)) =
        Quotient.mk _ (read j (U j)) ∧
      phys j = (vuv * v j) • ExteriorAlgebra.map (P j) (IsNilpotent.exp (read j (U j))) := by
  intro τ phase hphase s hs g ζ A U P C read keep T vacuum seed Y v huv hseed hT hvac hv phys j hj
  let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
    keep (fun k => read k (A k)) seed
  have hA (k : ℕ) : FiniteVolumeJetChart.Balanced (A k) :=
    (O.gridCorrection k).periodizedChart_balanced Γ _ _ κ ρ (s k) hκ hρ (hs k) _
  have hg (k : ℕ) (w : Fin 2) (q : ℝ × ℝ) (hn : g k w q ≠ 0) :
      momentumNorm (D.A q) ≤ 2 * s k := by
    change O.normalizedShells k w q ≠ 0 at hn
    rw [O.normalizedShells_eq_gridMultiplier_of_causal hO k] at hn
    exact (jetWickAdaptedRunningMultiplier_support D k w _ _ _ false
      (Function.mem_support.mpr hn)).2
  obtain ⟨hZ, hclass⟩ :=
    (finiteVolumeAdaptedNormalizedPartitionHistory_connected_eq_gridCharts_of_summable
      Γ D θ hθ grid site g hg κ ρ cΓ hρ hcΓ ζ t ht A U₀ hA hU₀ last) hT hvac j hj
  have hnil : IsNilpotent (read 0 U₀) :=
    finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p τ grid κ ρ (s 0) U₀ hU₀
  have hunit : v 0 = 1 := by
    change grassmannScalarPart d seed = 1
    dsimp only [seed]
    rw [grassmannScalarPart_exteriorMap, grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp (read 0 U₀)) = 1
    rw [IsNilpotent.map_exp hnil]
    have haug := hnil.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    rw [isNilpotent_iff_eq_zero.mp haug, IsNilpotent.exp_zero]
  have hnormalize : Z j = (v j)⁻¹ • Y j :=
    (finiteVolumeNormalizedPartitionHistory_vacua_of_prefixNonzero C (fun _ => LinearMap.id)
      keep (fun k => read k (A k)) seed last hunit hv).1 j hj
  change Z j = ExteriorAlgebra.map (P j) (IsNilpotent.exp (read j (U j))) at hZ
  have hphys : phys j = vuv • Y j := by
    unfold phys Y
    rw [hseed, finiteVolumeUnnormalizedPartitionHistory_smul_seed]
  have hnormalized : (grassmannScalarPart d (phys j))⁻¹ • phys j = Z j := by
    rw [hphys, map_smul, smul_eq_mul, hnormalize, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ huv, mul_one]
  dsimp only
  rw [hnormalized]
  refine ⟨hclass, ?_⟩
  rw [hphys, ← hZ, hnormalize, smul_smul, mul_assoc, mul_inv_cancel₀ (hv j hj), mul_one]

end TiltedIsing.Impl.RG
