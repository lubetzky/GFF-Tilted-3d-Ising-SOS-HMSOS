-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityProjectedUnitStep
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractionAssembly
import all TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import TiltedIsing.Impl.RG.DensityPhysicalTrimPairing

public section

namespace TiltedIsing.Impl.RG.Packet3

set_option backward.isDefEq.respectTransparency false in
/-- The first receiving chart of an Item 5 unit has the projected
branching column as its state. The birth is a local contact with
zero incoming centered remainder. -/
theorem Item5PrimitivePrefix.unitChart_birth_of_projectedOperators_atWeight (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ →
      0 < ρ → ∀ (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
      ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false)), (B.history 0).2 = 0 →
      ∀ (j : ℕ) (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) (J : JetKernel D.shell.p),
      ∀ (op : HmsosSampledOneSourceShellOperators D O κ ρ C j)
        (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
      let s := infraredScale D.shell j
      let ζ := O.prescribedHistory.normalization j
      let g := sourceRGPairing D O.normalizedShells j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      let γ (u v : Fin 2) : ℂ := if (u, v) = (a, b) then 1 else 0
      (∀ (κ' ρ' s' : ℝ) (Y : SourceRGRawKernel) (x : SourceRGRawSourceSpace),
        (∀ i, x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          Y (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, P x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) →
      B.paired j = g → B.sourcePrepared j [] = J.value → 1 + B.outgoing j = ζ →
      (B.history (j + 1)).2 = B.outgoing j →
      SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) →
      s ≤ 1 → ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      (sourceRGActionSetoid D j).r J V →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
      Exists (fun Q : HmsosSampledOneSourceChartAt D (j + 1) κ ρ
        ((B.withUnitSource j e a b).sourcePrepared (j + 1) [e]) =>
        Eq Q.state (P (op.branchRemainder (γ, 0)))) := by
  classical
  intro D
  intro κ ρ κFlow ρFlow K C c₁ cΓ M hκ hρ O hCausal hNorm hNormSmall hDegree hSmall hM
    B hz j e he a b J op P s ζ g V γ hP hPair hOrd hOut hHist H hs hCut hSelf hBranch
    hAction hJ hJsmall hV hVbound
  let U := (B.withUnitSource j e a b).sourcePrepared j [e]
  have hU : U = sourceLocal e γ := by
    simpa only [U, γ, Prod.mk.injEq] using B.withUnitSource_sourcePrepared_birth hz j e a b
  have hΓ : sourceRGRawBilinearReadout U = γ := by
    rw [hU]
    funext u v
    have h := item5_bilinearSymbol_zero (sourceLocal e γ) e u v
    have hLeg : (fun i => ((![jetBlackLabel u, jetWhiteLabel v] : Fin 2 → Fin 4) i,
        JetMultiIndex.zero)) =
        ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)] := by
      funext i
      fin_cases i <;> rfl
    rw [he, hLeg] at h
    simp only [add_zero] at h
    exact h.symm.trans (item5_sourceLocal_read e γ u v)
  have hExt : SourceRGRawExteriorField U := by
    rw [hU]
    exact sourceLocal_exteriorField e γ
  have hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
    rw [hU]
    exact sourceLocal_discMass_summable e γ κ ρ s
  have hZero := B.withUnitSource_birth_centeredPairing_zero A hz j e a b
  have hBirth : HmsosSampledSourceCenteredPairingAt D j U 0 := by
    simpa only [he, add_zero, D, U] using hZero
  obtain ⟨W, hW, hCoord, hWext, hWdegree⟩ := op.physicalRemainder_of_centeredPairing
    hCausal hNorm hNormSmall hκ hρ hDegree hSmall hM H J U 0 0 P hP
    hs hCut hSelf hBranch hAction hJ hJsmall hV hVbound hExt
    (⟨by simp, by simp⟩) (by simp) hDisc hBirth (by intro i; simp)
  let Z := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g J.value U)
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hBil : sourceBilinearMass κ s (bilinear e Z) < ⊤ :=
    sourceBilinearMass_of_incomingContraction G hρ ζ hSelf hBranch J hJ hJsmall U hDisc e he True
  have hTrimmed := physicalSourceR_centeredPairing_of_bilinearMass_atWeight A hκ j e Z (normalizedMarkedContraction_exterior g ζ J hExt)
    (sourceRGRawNormalizedMarkedContraction_rows_summable_of_discMass
      G hκ hρ ζ hSelf hBranch J hJ hJsmall U hDisc) hBil
  have hNext : (B.withUnitSource j e a b).sourcePrepared (j + 1) [e] =
      (physicalKernelChart A false).sourceR (j + 1) e Z := by
    rw [B.withUnitSource_sourcePrepared_succ_birth_eq_normalizedTrim hz j e a b hHist,
      hOut, hPair, hOrd]
  have hFinal : HmsosSampledSourceCenteredPairingAt D (j + 1)
      ((B.withUnitSource j e a b).sourcePrepared (j + 1) [e]) W := by
    rw [hNext]
    exact (by simpa only [he, add_zero] using hTrimmed :
      HmsosSampledSourceCenteredPairingAt D (j + 1)
        ((physicalKernelChart A false).sourceR (j + 1) e Z) Z).trans hW
  refine ⟨⟨P (op.branchRemainder (γ, 0)), W, ?_, hFinal, hWext, hWdegree⟩, rfl⟩
  simpa only [map_zero, zero_add, hΓ] using hCoord

/-- The finite-cap form follows from the identity at every positive spatial weight. -/
theorem Item5PrimitivePrefix.unitChart_birth_of_projectedOperators (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ → κ ≤ κ₀ →
      0 < ρ → ∀ (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
      ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false)), (B.history 0).2 = 0 →
      ∀ (j : ℕ) (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) (J : JetKernel D.shell.p),
      ∀ (op : HmsosSampledOneSourceShellOperators D O κ ρ C j)
        (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
      let s := infraredScale D.shell j
      let ζ := O.prescribedHistory.normalization j
      let g := sourceRGPairing D O.normalizedShells j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      let γ (u v : Fin 2) : ℂ := if (u, v) = (a, b) then 1 else 0
      (∀ (κ' ρ' s' : ℝ) (Y : SourceRGRawKernel) (x : SourceRGRawSourceSpace),
        (∀ i, x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          Y (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, P x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) →
      B.paired j = g → B.sourcePrepared j [] = J.value → 1 + B.outgoing j = ζ →
      (B.history (j + 1)).2 = B.outgoing j →
      SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) →
      s ≤ 1 → ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      (sourceRGActionSetoid D j).r J V →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
      Exists (fun Q : HmsosSampledOneSourceChartAt D (j + 1) κ ρ
        ((B.withUnitSource j e a b).sourcePrepared (j + 1) [e]) =>
        Eq Q.state (P (op.branchRemainder (γ, 0)))) := by
  exact ⟨1, zero_lt_one, fun hκ _ => Item5PrimitivePrefix.unitChart_birth_of_projectedOperators_atWeight A hκ⟩

end TiltedIsing.Impl.RG.Packet3
