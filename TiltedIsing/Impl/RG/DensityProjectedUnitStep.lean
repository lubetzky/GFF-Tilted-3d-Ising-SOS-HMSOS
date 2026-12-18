-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWeightedUnitTransport
public import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractionAssembly
import all TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry

public section

namespace TiltedIsing.Impl.RG.Packet3

set_option backward.isDefEq.respectTransparency false in
/-- On a positive-lag unit, the same shell operators and exterior
projection advance the centered representative. The actual trim
and the weighted carry use the same incoming and outgoing units. -/
theorem Item5PrimitivePrefix.unitChart_succ_of_projectedOperators_atWeight (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ →
      0 < ρ → ∀ (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
      ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false)) {j k : ℕ}, k < j →
      ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) (J : JetKernel D.shell.p),
      ∀ (op : HmsosSampledOneSourceShellOperators D O κ ρ C j)
        (P carry : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
      let s := infraredScale D.shell j
      let ζ := O.prescribedHistory.normalization j
      let g := sourceRGPairing D O.normalizedShells j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      let weight (l : ℕ) := sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell l)
      (∀ (κ' ρ' s' : ℝ) (Y : SourceRGRawKernel) (x : SourceRGRawSourceSpace),
        (∀ i, x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          Y (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, P x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) →
      (∀ (x : SourceRGRawSourceSpace) (Y : SourceRGRawKernel),
        (∀ i, x i = (weight j i : ℂ) * Y (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, carry x i = (weight (j + 1) i : ℂ) *
          sourceRGRawNormalize ζ Y (2 * i.1 + 2) i.2.1 i.2.2) →
      B.paired j = g → B.sourcePrepared j [] = J.value → 1 + B.outgoing j = ζ →
      (B.history (j + 1)).2 = B.outgoing j →
      SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) →
      s ≤ 1 → ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      (sourceRGActionSetoid D j).r J V →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      ∀ R : HmsosSampledOneSourceChartAt D j κ ρ U,
      Exists (fun Q : HmsosSampledOneSourceChartAt D (j + 1) κ ρ
        ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) =>
        Eq Q.state (carry R.state +
          P (op.selfRemainder R.state + op.branchRemainder ((0 : Fin 2 → Fin 2 → ℂ), R.state)))) := by
  intro D
  intro κ ρ κFlow ρFlow K C c₁ cΓ M hκ hρ O hCausal hNorm hNormSmall hDegree hSmall hM
    B j k hk e he a b J op P carry s ζ g V U weight hP hCarry hPair hOrd hOut hHist
    H hs hCut hSelf hBranch hAction hJ hJsmall hV hVbound hUext hU R
  have hΓ : sourceRGRawBilinearReadout U = 0 := by
    funext u v
    have hLeg : (fun i => ((![jetBlackLabel u, jetWhiteLabel v] : Fin 2 → Fin 4) i,
        JetMultiIndex.zero)) =
        ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)] := by
      funext i
      fin_cases i <;> rfl
    have hZero (x : Fin 2 → ℤ × ℤ) : U 2
        ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)] x = 0 := by
      rw [← hLeg]
      exact B.withUnitSource_sourcePrepared_zeroDerivative_of_lt
        hk e a b ![jetBlackLabel u, jetWhiteLabel v] x
    simp only [sourceRGRawBilinearReadout, hZero, tsum_zero, Pi.zero_apply]
  obtain ⟨W, hW, hCoord, hWext, hWdegree⟩ := op.physicalRemainder_of_centeredPairing
    hCausal hNorm hNormSmall hκ hρ hDegree hSmall hM H J U R.representative R.state P hP
    hs hCut hSelf hBranch hAction hJ hJsmall hV hVbound hUext R.exterior
    R.positive_even hU R.pairing R.coordinate
  let C' := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g J.value U)
  let Z := sourceRGRawNormalize ζ (sourceRGRawAdd U (sourceRGRawMarkedContraction g J.value U))
  have hZ : Z = sourceRGRawAdd (sourceRGRawNormalize ζ U) C' := by
    funext n α x
    exact mul_add _ _ _
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := H.1.2
  have hBil : sourceBilinearMass κ s (bilinear e Z) < ⊤ := by
    rw [hZ]
    exact sourceBilinearMass_of_incomingContraction G hρ ζ hSelf hBranch J hJ hJsmall U hU e he False
  have hRow (l : ℕ) (α : Fin (2 * l + 2) → JetLeg) : Summable (Z (2 * l + 2) α) := by
    rw [hZ]
    exact ((sourceRGRawRows_summable_of_discMass hκ.le hρ G.scale_pos U hU l α).mul_left
      (ζ⁻¹ ^ ((2 * l + 2) / 2))).add
      (sourceRGRawNormalizedMarkedContraction_rows_summable_of_discMass
        G hκ hρ ζ hSelf hBranch J hJ hJsmall U hU l α)
  have hZext : SourceRGRawExteriorField Z := by
    rw [hZ]
    exact sourceRGRawExteriorField.normalize_add hUext (normalizedMarkedContraction_exterior g ζ J hUext) ζ
  let v := P (op.selfRemainder R.state + op.branchRemainder (0, R.state))
  have hv : ∀ i, v i = (weight (j + 1) i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2 := by
    simpa only [hΓ] using hCoord
  have hZeq : sourceRGRawNormalize (1 + B.outgoing j)
      (sourceRGRawAdd ((B.withUnitSource k e a b).sourcePrepared j [e])
        (sourceRGRawMarkedContraction (B.paired j) (B.sourcePrepared j [])
          ((B.withUnitSource k e a b).sourcePrepared j [e]))) = Z := by
    rw [hPair, hOrd, hOut]
  obtain ⟨hNew, hWeight, hExt, hDegree'⟩ :=
    withUnitSource_succ_weightedRepresentative_of_bilinearMass_atWeight A hκ B hk e a b (ρ := ρ) hHist R.representative W (carry R.state) v
      (by simpa only [he, add_zero] using R.pairing)
      (by simpa only [he, add_zero, hPair, hOrd, hOut] using hW)
      (by simpa only [hZeq] using hZext)
      (by simpa only [hZeq] using hRow)
      (by simpa only [hZeq] using hBil)
      (by simpa only [hOut] using hCarry _ _ R.coordinate) hv
      R.exterior hWext R.positive_even hWdegree
  exact ⟨⟨carry R.state + v, _, hWeight,
    by simpa only [he, add_zero] using hNew, hExt, hDegree'⟩, rfl⟩

/-- The finite-cap form follows from the identity at every positive spatial weight. -/
theorem Item5PrimitivePrefix.unitChart_succ_of_projectedOperators (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ → κ ≤ κ₀ →
      0 < ρ → ∀ (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
      ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false)) {j k : ℕ}, k < j →
      ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) (J : JetKernel D.shell.p),
      ∀ (op : HmsosSampledOneSourceShellOperators D O κ ρ C j)
        (P carry : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
      let s := infraredScale D.shell j
      let ζ := O.prescribedHistory.normalization j
      let g := sourceRGPairing D O.normalizedShells j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      let weight (l : ℕ) := sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell l)
      (∀ (κ' ρ' s' : ℝ) (Y : SourceRGRawKernel) (x : SourceRGRawSourceSpace),
        (∀ i, x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          Y (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, P x i = (sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s' i : ℂ) *
          sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) →
      (∀ (x : SourceRGRawSourceSpace) (Y : SourceRGRawKernel),
        (∀ i, x i = (weight j i : ℂ) * Y (2 * i.1 + 2) i.2.1 i.2.2) →
        ∀ i, carry x i = (weight (j + 1) i : ℂ) *
          sourceRGRawNormalize ζ Y (2 * i.1 + 2) i.2.1 i.2.2) →
      B.paired j = g → B.sourcePrepared j [] = J.value → 1 + B.outgoing j = ζ →
      (B.history (j + 1)).2 = B.outgoing j →
      SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) →
      s ≤ 1 → ‖jetAdaptedMomentumInverse D‖ * (4 * s) < Real.pi →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      (sourceRGActionSetoid D j).r J V →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      ∀ R : HmsosSampledOneSourceChartAt D j κ ρ U,
      Exists (fun Q : HmsosSampledOneSourceChartAt D (j + 1) κ ρ
        ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) =>
        Eq Q.state (carry R.state +
          P (op.selfRemainder R.state + op.branchRemainder ((0 : Fin 2 → Fin 2 → ℂ), R.state)))) := by
  exact ⟨1, zero_lt_one, fun hκ _ => Item5PrimitivePrefix.unitChart_succ_of_projectedOperators_atWeight A hκ⟩

end TiltedIsing.Impl.RG.Packet3
