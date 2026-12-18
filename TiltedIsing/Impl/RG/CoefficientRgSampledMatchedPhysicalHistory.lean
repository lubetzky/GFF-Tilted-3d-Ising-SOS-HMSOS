-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.RG.CoefficientRgReferenceProjectedActive
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # The actual compensated finite history in the sampled winding comparison -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The field ratio of the sampled member is the ratio of its own
positive cumulative normalizations (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.normalization_eq_referenceRatio_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) (j : ℕ) :
    O.prescribedHistory.normalization j =
      (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ) := by
  obtain ⟨t, x, -, -, -, -, -, hZ, -, hA, -⟩ := hO
  let H := sourceCriticalHistoryOfCoordinates t x
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  change O.referenceNormalization = R.Z at hZ
  have hj : 0 < R.Z j := hZ ▸ O.referenceNormalization_pos j
  rw [hA, hZ]
  change 1 + (R.z (j + 1) : ℂ) = _
  rw [(R.step j).2, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')]

/-- The real field substitution used in the finite history squares to
the inverse outgoing ratio of the same sampled member. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.referenceFieldScale_sq_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) (j : ℕ) :
    ((Real.sqrt (O.referenceNormalization j / O.referenceNormalization (j + 1)) : ℝ) : ℂ) ^ 2 =
      (O.prescribedHistory.normalization j)⁻¹ := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (div_pos (O.referenceNormalization_pos j)
    (O.referenceNormalization_pos (j + 1))).le, Complex.ofReal_div,
    O.normalization_eq_referenceRatio_of_causal hO j, inv_div]

/-- Transfer the signed winding comparison for the full chart history to
the retained class from the actual compensated ultraviolet partition.
The running covariance, local counterterms, and field substitutions are
those of the same sampled member. The actual unnormalized history keeps
the ultraviolet scalar and its accumulated finite shell scalar.
A winding comparison on a larger mode set restricts to the actual
nonzero cutoff set (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.physicalHistory_eq_of_seed_and_winding
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow) (hO : O.FlowIsCausal)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (Zuv : Algebra d) (vuv : ℂ) (U₀ : FiniteVolumeJetChart Γ)
    (hU₀ : FiniteVolumeJetChart.Balanced U₀) (last : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let s := infraredScale D.shell
    let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
    let A j := (O.gridCorrection j).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j) hκ hρ (hs j)
      (O.gridCorrection_finiteAt j κ ρ)
    let q := finiteVolumeBBFGridMomentum Γ τ ∘ grid
    let S j := coefficientRgRetainedCutoffModes D j q
    let P j := finiteVolumeActiveModeProjection (S j)
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (O.normalizedShells j)
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let t j : ℂ := Real.sqrt (O.referenceNormalization j / O.referenceNormalization (j + 1))
    let keep j := t j • P (j + 1)
    let seed := IsNilpotent.exp (read 0 U₀)
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun j => t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (fun j => read j (A j)) seed
    let Y := finiteVolumeUnnormalizedPartitionHistory C (fun _ => LinearMap.id)
      keep (fun j => read j (A j)) (ExteriorAlgebra.map (P 0) seed)
    let v j := grassmannScalarPart d (Y j)
    vuv ≠ 0 → ExteriorAlgebra.map (P 0) Zuv = vuv • ExteriorAlgebra.map (P 0) seed →
    (∀ j ≤ last, v j ≠ 0) →
    ∀ (U W : ℕ → FiniteVolumeJetChart Γ) (err : ℕ → ℝ) (B : ℕ → Finset (Fin d)),
    (∀ j ≤ last, S j ⊆ B j) →
    let Pchart j := finiteVolumeActiveModeProjection (B j)
    (∀ j ≤ last, ExteriorAlgebra.map (Pchart j) (finiteVolumeConnectedInteraction (Z j)) =
        ExteriorAlgebra.map (Pchart j) (read j (U j)) ∧ ‖U j - W j‖ ≤ err j) →
    let phys := finiteVolumeUnnormalizedPartitionHistory C (fun _ => LinearMap.id)
      keep (fun j => read j (A j)) (ExteriorAlgebra.map (P 0) Zuv)
    ∀ j ≤ last,
      let Zphys := (grassmannScalarPart d (phys j))⁻¹ • phys j
      (Quotient.mk _ (finiteVolumeConnectedInteraction Zphys) : FiniteVolumeModeClass (P j)) =
        Quotient.mk _ (read j (U j)) ∧
      ‖U j - W j‖ ≤ err j ∧
      phys j = (vuv * v j) • ExteriorAlgebra.map (P j) (Z j) := by
  intro τ phase hphase s hs A q S P C read t keep seed Z Y v huv hseed hv U W err B hB
    Pchart hwind phys j hj
  have hA (k : ℕ) : IsNilpotent (read k (A k)) :=
    finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p τ grid κ ρ (s k) _
      ((O.gridCorrection k).periodizedChart_balanced Γ _ _ κ ρ (s k) hκ hρ (hs k) _)
  have hsupp (k : ℕ) (i : Fin d) (hi : i ∉ S k) :
      O.normalizedShells k (grid i).1 (q i) = 0 := by
    rw [O.normalizedShells_eq_gridMultiplier_of_causal hO k]
    apply jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hactive := coefficientRgReferenceFiniteHistory_restrict_eq_of_supported S
    (fun k => coefficientRgRetainedCutoffModes_succ_subset D k q)
    (fun k i => O.normalizedShells k (grid i).1 (q i)) hsupp t
    (fun k => read k (A k)) hA seed j
  change ExteriorAlgebra.map (P j) (Z j) =
    finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) keep
      (fun k => read k (A k)) (ExteriorAlgebra.map (P 0) seed) j at hactive
  have hunit : v 0 = 1 := by
    change grassmannScalarPart d (ExteriorAlgebra.map (P 0) seed) = 1
    rw [grassmannScalarPart_exteriorMap, grassmannScalarPart_eq_augmentation]
    have hnil : IsNilpotent (read 0 U₀) :=
      finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p τ grid κ ρ (s 0) _ hU₀
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp (read 0 U₀)) = 1
    rw [IsNilpotent.map_exp hnil,
      isNilpotent_iff_eq_zero.mp (hnil.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)),
      IsNilpotent.exp_zero]
  have hnormalized := (finiteVolumeNormalizedPartitionHistory_vacua_of_prefixNonzero C
    (fun _ => LinearMap.id) keep (fun k => read k (A k))
    (ExteriorAlgebra.map (P 0) seed) last hunit hv).1 j hj
  change _ = (v j)⁻¹ • Y j at hnormalized
  rw [hnormalized] at hactive
  have hphys : phys j = vuv • Y j := by
    dsimp only [phys, Y]
    rw [hseed, finiteVolumeUnnormalizedPartitionHistory_smul_seed]
  have hphysnorm : (grassmannScalarPart d (phys j))⁻¹ • phys j =
      ExteriorAlgebra.map (P j) (Z j) := by
    rw [hactive, hphys, map_smul, smul_eq_mul, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ huv, mul_one]
  have hproj : (P j).comp (P j) = P j := finiteVolumeActiveModeProjection_comp _ _ (by rfl)
  refine ⟨Quotient.sound ?_, (hwind j hj).2, ?_⟩
  change ExteriorAlgebra.map (P j)
    (finiteVolumeConnectedInteraction ((grassmannScalarPart d (phys j))⁻¹ • phys j)) =
      ExteriorAlgebra.map (P j) (read j (U j))
  · rw [hphysnorm, ← finiteVolumeConnectedInteraction_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hproj]
    have hle : (P j).comp (Pchart j) = P j := finiteVolumeActiveModeProjection_comp _ _ (hB j hj)
    have hw := congrArg (ExteriorAlgebra.map (P j)) (hwind j hj).1
    simpa only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hle] using hw
  · rw [hactive, hphys, smul_smul, mul_assoc, mul_inv_cancel₀ (hv j hj), mul_one]

end TiltedIsing.Impl.RG
