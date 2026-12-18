-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalProjection
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhaseOperators
import Mathlib.Tactic

/-! # The local projection at a nonzero marked origin -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Conjugate the signed single-child local operator by the
isometric incoming and outgoing Fermi phases. -/
@[expose] noncomputable def sourceRGRawTransportSelfLocal (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ)
    (L : SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ)) :
    SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  (sourceRGRawLocalPhaseIsometry p u).toContinuousLinearMap.comp
    (L.comp (sourceRGRawSourcePhaseIsometry p (-u)).toContinuousLinearMap)

/-- Conjugate the branching local operator on the product of the
local readout and the weighted remainder. -/
@[expose] noncomputable def sourceRGRawTransportBranchLocal (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ)
    (T : ((Fin 2 → Fin 2 → ℂ) × SourceRGRawSourceSpace) →L[ℂ] (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 2 → Fin 2 → ℂ) × SourceRGRawSourceSpace) →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  (sourceRGRawLocalPhaseIsometry p u).toContinuousLinearMap.comp
    (T.comp ((sourceRGRawLocalPhaseIsometry p (-u)).toContinuousLinearMap.prodMap
      (sourceRGRawSourcePhaseIsometry p (-u)).toContinuousLinearMap))

/-- The local branch and self maps keep their operator bounds
after changing the origin. -/
theorem sourceRGRawTransportLocal_norm_le (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ)
    (L : SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ))
    (T : ((Fin 2 → Fin 2 → ℂ) × SourceRGRawSourceSpace) →L[ℂ] (Fin 2 → Fin 2 → ℂ)) :
    ‖sourceRGRawTransportSelfLocal p u L‖ ≤ ‖L‖ ∧
      ‖sourceRGRawTransportBranchLocal p u T‖ ≤ ‖T‖ := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_),
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)⟩
  · change ‖sourceRGRawLocalPhaseIsometry p u (L (sourceRGRawSourcePhaseIsometry p (-u) x))‖ ≤ _
    rw [(sourceRGRawLocalPhaseIsometry p u).norm_map, ← (sourceRGRawSourcePhaseIsometry p (-u)).norm_map x]
    exact L.le_opNorm _
  · change ‖sourceRGRawLocalPhaseIsometry p u (T (sourceRGRawLocalPhaseIsometry p (-u) x.1,
      sourceRGRawSourcePhaseIsometry p (-u) x.2))‖ ≤ _
    rw [(sourceRGRawLocalPhaseIsometry p u).norm_map]
    refine (T.le_opNorm _).trans_eq ?_
    rw [Prod.norm_def, (sourceRGRawLocalPhaseIsometry p (-u)).norm_map,
      (sourceRGRawSourcePhaseIsometry p (-u)).norm_map, ← Prod.norm_def]

private theorem markedContraction_recenterSource_fermiPhase_neg
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (U : SourceRGRawKernel) (u : ℤ × ℤ) :
    sourceRGRawMarkedContraction g (V.recenterSource u).value U =
      sourceRGRawFermiPhase p u
        (sourceRGRawMarkedContraction g V.value (sourceRGRawFermiPhase p (-u) U)) := by
  have h := sourceRGRawMarkedContraction_recenterSource_fermiPhase g V
    (sourceRGRawFermiPhase p (-u) U) u
  rwa [sourceRGRawFermiPhase_neg_cancel] at h

set_option backward.isDefEq.respectTransparency false in
/-- The local normalized signed step at the marked origin is the sum
of the two phase-transported operators. The readout uses all four
ordered flavor pairs and the ordinary input is recentered with the
marked derivative (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceMarkedLocalProjection_of_adaptedRepresentative
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (H : SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (u : ℤ × ℤ) (U W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hW : SourceRGRawExteriorField W)
    (hdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0)
    (hPair : ∀ n, 2 ≤ n → Even n → ∀ φ : JetLowFamily Real.pi n,
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l))
    (hΓ : sourceRGRawBilinearReadout U = sourceRGRawBilinearReadout W) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let E := Fin 2 → Fin 2 → ℂ
    let Γ := sourceRGRawBilinearReadout U
    let contact := hmsosSampledSourceLocalContactColumn g ζ V.value
    let column := hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V.value
    s ≤ 1 → V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2) →
    ∀ (L : SourceRGRawSourceSpace →L[ℂ] E) (T : (E × SourceRGRawSourceSpace) →L[ℂ] E),
      (∀ v', HasSum (fun i => v' i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) (L v')) →
      (∀ γ v', HasSum (fun i => v' i • column i)
        (T (γ, v') - ∑ a, ∑ b, γ a b • contact a b)) →
      ζ⁻¹ • sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g (V.recenterSource u).value U) =
        sourceRGRawTransportSelfLocal D.shell.p u L v +
          sourceRGRawTransportBranchLocal D.shell.p u T (Γ, v) := by
  intro s ζ g V E Γ contact column hs hV hVbound hreserve hU hv L T hL hT
  let p := D.shell.p
  let U' := sourceRGRawFermiPhase p (-u) U
  let W' := sourceRGRawFermiPhase p (-u) W
  let v' := sourceRGRawSourcePhaseIsometry p (-u) v
  have hv' i : v' i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W' (2 * i.1 + 2) i.2.1 i.2.2 := by
    change v i * renormalizedLatticeCharacter (jetWordMomentum p i.2.1) (-u) = _
    rw [hv i]
    simp only [W', sourceRGRawFermiPhase, mul_assoc]
  have hPair' n hn he := sourceRGRawFullLowPairing_fermiPhase p (-u) U W (hPair n hn he)
  have hΓ' : sourceRGRawBilinearReadout U' = sourceRGRawBilinearReadout W' := by
    simp only [U', W', sourceRGRawBilinearReadout_fermiPhase_isometry, hΓ]
  have hU' : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U' z.1 z.2.1 z.2.2‖) := by
    unfold U'
    rwa [hmsosSampledSourceDiscMass_fermiPhase]
  have hdeg' (n : ℕ) (hn : ∀ k, n ≠ 2 * k + 2) (α : Fin n → JetLeg)
      (x : Fin n → ℤ × ℤ) : W' n α x = 0 := by
    simp only [W', sourceRGRawFermiPhase, hdeg n hn α x, zero_mul]
  have h := hmsosSampledOneSourceLocalProjection_of_adaptedRepresentative O hcausal hnorm
    hnormSmall j hρ hdegree hsmall hM H U' W' v' (hW.fermiPhase p (-u)) hdeg'
    hPair' hΓ' hs hV hVbound hreserve hU' hv' L T (hL v') (hT _ v')
  rw [markedContraction_recenterSource_fermiPhase_neg g V U u,
    sourceRGRawBilinearReadout_fermiPhase_isometry]
  have hΓU : sourceRGRawBilinearReadout U' = sourceRGRawLocalPhaseIsometry p (-u) Γ :=
    sourceRGRawBilinearReadout_fermiPhase_isometry p (-u) U
  change ζ⁻¹ • sourceRGRawLocalPhaseIsometry p u
      (sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U')) =
    sourceRGRawLocalPhaseIsometry p u (L v') +
      sourceRGRawLocalPhaseIsometry p u (T (sourceRGRawLocalPhaseIsometry p (-u) Γ, v'))
  rw [← map_smul, ← map_add, ← hΓU]
  exact congrArg (sourceRGRawLocalPhaseIsometry p u) h

end TiltedIsing.Impl.RG
