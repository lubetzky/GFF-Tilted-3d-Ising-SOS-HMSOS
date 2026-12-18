-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityProjectedUnitBirth
public import TiltedIsing.Impl.RG.DensityProjectedUnitStep
public import TiltedIsing.Impl.RG.DensityPhysicalUnitContact
public import TiltedIsing.Impl.RG.CoefficientRgSourceFlowMemory

/-! # Physical block memory on the Item 5 unit prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

set_option backward.isDefEq.respectTransparency false in
/-- The physical unit follows the block flow from its projected birth through
every receiving shell. The signed entry uses the local block at birth
and the outgoing block on the iterated remainder at later shells. -/
theorem Item5PrimitivePrefix.memory_eq_unitMatrix_of_projectedOperators_atWeight (D : AdaptedInfraredCutoffData) :
    ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ → 0 < ρ →
    ∀ (O : CoefficientRgMatchedBulkFlowOutput (physicalNativeShellChart D) κFlow ρFlow),
    O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
    Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    ∀ (B : Item5PrimitivePrefix (physicalKernelChart D false)), (B.history 0).2 = 0 →
    let A := physicalNativeShellChart D
    ∀ (J : ℕ → JetKernel A.shell.p) (op : ∀ j, HmsosSampledOneSourceShellOperators A O κ ρ C j)
      (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (carry : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace),
    let s := infraredScale A.shell
    let ζ := O.prescribedHistory.normalization
    let W := sourceRGRawAnchoredRemainderWeight 0
    (∀ κ' ρ' s' (Y : SourceRGRawKernel) (v : SourceRGRawSourceSpace),
      (∀ i, v i = (W κ' ρ' s' i : ℂ) * Y (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P v i = (W κ' ρ' s' i : ℂ) * sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) →
    (∀ j (v : SourceRGRawSourceSpace) (Y : SourceRGRawKernel),
      (∀ i, v i = (W κ ρ (s j) i : ℂ) * Y (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (W κ ρ (s (j + 1)) i : ℂ) *
        sourceRGRawNormalize (ζ j) Y (2 * i.1 + 2) i.2.1 i.2.2) →
    (∀ j γ, S.α j γ = (op j).branchLocal (γ, 0)) →
    (∀ j γ, S.c j γ = P ((op j).branchRemainder (γ, 0))) →
    (∀ j v, S.t j v = carry j v + P ((op j).selfRemainder v + (op j).branchRemainder (0, v))) →
    (∀ j v, S.b j v = (op j).selfLocal v + (op j).branchLocal (0, v)) →
    (∀ j, B.paired j = sourceRGPairing A O.normalizedShells j ∧ B.sourcePrepared j [] = (J j).value ∧
      1 + B.outgoing j = ζ j ∧ (B.history (j + 1)).2 = B.outgoing j) →
    (∀ j, SourceRGShellBounds A j κ c₁ cΓ (O.normalizedShells j) ∧ s j ≤ 1 ∧
      ‖jetAdaptedMomentumInverse A‖ * (4 * s j) < Real.pi ∧
      Real.sqrt (‖(ζ j)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 ∧
      Real.sqrt (‖(ζ j)⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
      let V := sourceRGSourceFreeInput A O.normalizedShells O.prescribedHistory O.initialInteraction j
      (sourceRGActionSetoid A j).r (J j) V ∧
      (J j).FiniteAt κ ρ (s j) ∧ (c₁ / cΓ) * ((J j).normAt κ ρ (s j)).toReal ≤ 1 / 2 ∧
      V.FiniteAt κ ρ (s j) ∧ (V.normAt κ ρ (s j)).toReal ≤ M * O.dBeta) →
    ∀ (k : ℕ) (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
    (∀ j, k < j → let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      SourceRGRawExteriorField U ∧ Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s j) 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    ∀ j, k ≤ j → ∀ u w, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u w =
      B.unitMatrix j k e (u, w) (a, b) := by
  intro κ ρ κFlow ρFlow K C c₁ cΓ M hκ hρ O hCausal hNorm hNormSmall hDegree hSmall hM
    hLocalReserve B hz A J op P carry S s ζ W hP hCarry hα hc ht hb hMatch hShell k e he a b hDisc
  let γ : Fin 2 → Fin 2 → ℂ := fun i l => if (i, l) = (a, b) then 1 else 0
  let U (j : ℕ) := (B.withUnitSource k e a b).sourcePrepared j [e]
  have hChart (n : ℕ) :
      ∃ R : HmsosSampledOneSourceChartAt A (k + 1 + n) κ ρ (U (k + 1 + n)),
        R.state = sourceFlowPropagator S.t (k + 1) n (S.c k γ) := by
    induction n with
    | zero =>
      obtain ⟨hPair, hOrd, hOut, hHist⟩ := hMatch k
      obtain ⟨H, hs, hCut, hSelf, hBranch, hAction, hJ, hJsmall, hV, hVbound⟩ := hShell k
      obtain ⟨R, hR⟩ :=
        Item5PrimitivePrefix.unitChart_birth_of_projectedOperators_atWeight D hκ hρ O hCausal hNorm hNormSmall hDegree hSmall hM
          B hz k e he a b (J k) (op k) P hP hPair hOrd hOut hHist H hs hCut hSelf hBranch
          hAction hJ hJsmall hV hVbound
      exact ⟨R, by simpa only [sourceFlowPropagator, ContinuousLinearMap.id_apply, hc] using hR⟩
    | succ n ih =>
      let j := k + 1 + n
      have hj : k < j := by omega
      obtain ⟨R, hR⟩ := ih
      obtain ⟨hPair, hOrd, hOut, hHist⟩ := hMatch j
      obtain ⟨H, hs, hCut, hSelf, hBranch, hAction, hJ, hJsmall, hV, hVbound⟩ := hShell j
      obtain ⟨hExt, hMass⟩ := hDisc j hj
      obtain ⟨Q, hQ⟩ :=
        Item5PrimitivePrefix.unitChart_succ_of_projectedOperators_atWeight D hκ hρ O hCausal hNorm hNormSmall hDegree hSmall hM
          B hj e he a b (J j) (op j) P (carry j) hP (hCarry j) hPair hOrd hOut hHist
          H hs hCut hSelf hBranch hAction hJ hJsmall hV hVbound hExt hMass R
      refine ⟨Q, ?_⟩
      rw [sourceFlowPropagator_succ, ContinuousLinearMap.comp_apply, ← hR, ht]
      exact hQ
  intro j hj u w
  rcases hj.eq_or_lt with rfl | hj
  · obtain ⟨hPair, hOrd, hOut, _⟩ := hMatch k
    obtain ⟨H, hs, _, hSelf, _, hAction, hJ, hJsmall, hV, hVbound⟩ := hShell k
    exact packet8_physicalMemory_self_eq_unitMatrix_of_ordinaryAction A O hCausal hNorm hNormSmall k
      hρ hDegree hSmall hM H S (op k) (hα k) B hz (J k) e he a b u w hPair hOrd hOut
      hAction hJ hJsmall hs hV hVbound hSelf
  have hIndex : k + 1 + (j - (k + 1)) = j := by omega
  have hAt := hChart (j - (k + 1))
  rw [hIndex] at hAt
  obtain ⟨R, hR⟩ := hAt
  obtain ⟨hPair, hOrd, hOut, _⟩ := hMatch j
  obtain ⟨H, hs, _, hSelf, _, hAction, hJ, hJsmall, hV, hVbound⟩ := hShell j
  obtain ⟨hExt, hMass⟩ := hDisc j hj
  rw [SourceFlowBlocks.memory, ite_eq_left hj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← hR, hb]
  symm
  exact B.unitMatrix_eq_localOperators_of_centeredPairing O hCausal hNorm hNormSmall hj hρ hDegree
    hSmall hM H (op j) hz e he a b (J j) R.representative R.state hPair hOrd hOut
    hAction hJ hJsmall hs hV hVbound hSelf hLocalReserve hExt R.exterior R.positive_even hMass
    (by simpa only [he, add_zero] using R.pairing) R.coordinate u w

/-- The finite-cap form follows from the identity at every positive spatial weight. -/
theorem Item5PrimitivePrefix.memory_eq_unitMatrix_of_projectedOperators (D : AdaptedInfraredCutoffData) :
    ∃ cap > (0 : ℝ), ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    ∀ (O : CoefficientRgMatchedBulkFlowOutput (physicalNativeShellChart D) κFlow ρFlow),
    O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
    Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    ∀ (B : Item5PrimitivePrefix (physicalKernelChart D false)), (B.history 0).2 = 0 →
    let A := physicalNativeShellChart D
    ∀ (J : ℕ → JetKernel A.shell.p) (op : ∀ j, HmsosSampledOneSourceShellOperators A O κ ρ C j)
      (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (carry : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace),
    let s := infraredScale A.shell
    let ζ := O.prescribedHistory.normalization
    let W := sourceRGRawAnchoredRemainderWeight 0
    (∀ κ' ρ' s' (Y : SourceRGRawKernel) (v : SourceRGRawSourceSpace),
      (∀ i, v i = (W κ' ρ' s' i : ℂ) * Y (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P v i = (W κ' ρ' s' i : ℂ) * sourceRGRawExteriorProject Y (2 * i.1 + 2) i.2.1 i.2.2) →
    (∀ j (v : SourceRGRawSourceSpace) (Y : SourceRGRawKernel),
      (∀ i, v i = (W κ ρ (s j) i : ℂ) * Y (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (W κ ρ (s (j + 1)) i : ℂ) *
        sourceRGRawNormalize (ζ j) Y (2 * i.1 + 2) i.2.1 i.2.2) →
    (∀ j γ, S.α j γ = (op j).branchLocal (γ, 0)) →
    (∀ j γ, S.c j γ = P ((op j).branchRemainder (γ, 0))) →
    (∀ j v, S.t j v = carry j v + P ((op j).selfRemainder v + (op j).branchRemainder (0, v))) →
    (∀ j v, S.b j v = (op j).selfLocal v + (op j).branchLocal (0, v)) →
    (∀ j, B.paired j = sourceRGPairing A O.normalizedShells j ∧ B.sourcePrepared j [] = (J j).value ∧
      1 + B.outgoing j = ζ j ∧ (B.history (j + 1)).2 = B.outgoing j) →
    (∀ j, SourceRGShellBounds A j κ c₁ cΓ (O.normalizedShells j) ∧ s j ≤ 1 ∧
      ‖jetAdaptedMomentumInverse A‖ * (4 * s j) < Real.pi ∧
      Real.sqrt (‖(ζ j)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 ∧
      Real.sqrt (‖(ζ j)⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
      let V := sourceRGSourceFreeInput A O.normalizedShells O.prescribedHistory O.initialInteraction j
      (sourceRGActionSetoid A j).r (J j) V ∧
      (J j).FiniteAt κ ρ (s j) ∧ (c₁ / cΓ) * ((J j).normAt κ ρ (s j)).toReal ≤ 1 / 2 ∧
      V.FiniteAt κ ρ (s j) ∧ (V.normAt κ ρ (s j)).toReal ≤ M * O.dBeta) →
    ∀ (k : ℕ) (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
    (∀ j, k < j → let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      SourceRGRawExteriorField U ∧ Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s j) 0 z * ‖U z.1 z.2.1 z.2.2‖) →
    ∀ j, k ≤ j → ∀ u w, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u w =
      B.unitMatrix j k e (u, w) (a, b) := by
  exact ⟨1, zero_lt_one, fun hκ _ => Item5PrimitivePrefix.memory_eq_unitMatrix_of_projectedOperators_atWeight D hκ⟩

end TiltedIsing.Impl.RG.Packet3
