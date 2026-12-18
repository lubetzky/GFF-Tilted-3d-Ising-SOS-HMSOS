-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityProjectedUnitMemory
public import TiltedIsing.Impl.RG.DensitySelectedUnitCausal
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCarryOperator
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExteriorProjection
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds

/-! # Projected physical memory on the matched density trajectory -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Transfer

set_option backward.isDefEq.respectTransparency false in
/-- The selected physical prefix supplies its own incoming unit mass, shell
pairing and divisor. One spatial cap works across the matched members.
The exterior projection and weighted carry are chosen before each block system. -/
theorem p8YPhysical_memory_eq_unitMatrix_of_projectedOperators_uniform :
    ∃ cap > (0 : ℝ),
    ∀
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched),
    ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    ∀ (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
    O.FlowIsCausal → O.toProduction.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    T.history = O.flow.history → 50 * Real.sqrt cΓ ≤ ρ →
    (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
    let D := T.native
    let J := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
    (∀ j, let s := infraredScale D.shell j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) ∧ s ≤ 1 ∧
      (sourceRGActionSetoid D j).r (J j) V ∧
      (J j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((J j).normAt κ ρ s).toReal ≤ 1 / 2 ∧
      V.FiniteAt κ ρ s ∧ (V.normAt κ ρ s).toReal ≤ M * O.dBeta) →
    ∃ (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (carry : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
    ‖P‖ ≤ 1 ∧ (∀ j, ‖carry j‖ ≤ 289 / 512) ∧
    (∀ κ' ρ' s' (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace),
      let W := sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s'
      (∀ i, v i = (W i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P v i = (W i : ℂ) * sourceRGRawExteriorProject U (2 * i.1 + 2) i.2.1 i.2.2) ∧
    (∀ j (v : SourceRGRawSourceSpace) (U : SourceRGRawKernel),
      let W := fun n => sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell n)
      (∀ i, v i = (W j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (W (j + 1) i : ℂ) *
        sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2) ∧
    ∀ (op : ∀ j, HmsosSampledOneSourceShellOperators D O.toProduction κ ρ C j)
      (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace),
    (∀ j γ, S.α j γ = (op j).branchLocal (γ, 0)) →
    (∀ j γ, S.c j γ = P ((op j).branchRemainder (γ, 0))) →
    (∀ j v, S.t j v = carry j v + P ((op j).selfRemainder v + (op j).branchRemainder (0, v))) →
    (∀ j v, S.b j v = (op j).selfLocal v + (op j).branchLocal (0, v)) →
    ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
    ∀ u v, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u v =
      (packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k e (u, v) (a, b) := by
  obtain ⟨cap, hCap, hMass⟩ := p8YPhysical_unitDiscMass_of_shellBounds_uniform
  refine ⟨cap, hCap, ?_⟩
  intro F β x y d hb hx w T hT κ ρ κFlow ρFlow K C c₁ cΓ M hκ hκcap hρ O
    hCausal hNorm hSmallNorm hHistory hGram hSmall hM D J hShell
  have hDegree : 16 * Real.sqrt cΓ ≤ ρ := by linarith [Real.sqrt_nonneg cΓ]
  have hGramRatio : Real.sqrt cΓ / ρ ≤ 1 / 50 :=
    (div_le_iff₀ hρ).mpr (by linarith only [hGram])
  have hLocal : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have h : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [h, hGramRatio]
  have hCausal' : O.toProduction.FlowIsCausal := hCausal
  have hInv (j : ℕ) : ‖(O.prescribedHistory.normalization j)⁻¹‖ ≤ 17 / 16 := by
    have h := O.toProduction.sourceNormalization_inv_norm_le_of_causal hCausal' hNorm
      (hSmallNorm.trans (by norm_num)) j
    change ‖(O.prescribedHistory.normalization j)⁻¹‖ ≤ 1 + 2 * (K * O.dBeta ^ 2) at h
    exact h.trans (by linarith only [hSmallNorm])
  have hSqrt (j : ℕ) : Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) ≤ 3 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hInv j]⟩
  have hSelf (j : ℕ) : Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) +
      Real.sqrt cΓ / ρ ≤ 4 / 5 := by linarith only [hSqrt j, hGramRatio]
  have hBranch (j : ℕ) : Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith only [hSqrt j, hGramRatio]
  obtain ⟨P, hPbound, hP⟩ := sourceRGRawExteriorProjection_exists
  have hCarry j := O.toProduction.sourceAnchoredCarryOperator_of_causal hCausal' hNorm hSmallNorm
    (le_refl (0 : ℝ)) hκ.le hρ.le j
  dsimp only at hCarry
  choose carry hCarryBound hCarry using hCarry
  refine ⟨P, carry, hPbound, hCarryBound, hP, hCarry, ?_⟩
  intro op S hα hc ht hb e he a b j k hjk
  let B := (packet8NativeRunYPhysical T).toPrimitive
  have hMatch := p8YPhysical_shellInputs_of_causalFlow T hT O hCausal hHistory
  have hPres (j : ℕ) : O.prescribedHistory.normalization j = T.prescription.normalization j :=
    (hMatch j).2.2.1.symm.trans (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).2.1
  have hShells : O.normalizedShells = T.shells := by
    obtain ⟨_, _, _, _, _, hHist, _, _, hShells, _, _⟩ := hCausal
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hHist]
    exact hShells
  refine Item5PrimitivePrefix.memory_eq_unitMatrix_of_projectedOperators_atWeight
    (movingNativeChart T.outer) hκ hρ O.toProduction hCausal' hNorm hSmallNorm hDegree hSmall hM
    hLocal B (packet8NativeRunYPhysical_initialRatio T) J op P carry S hP hCarry hα hc ht hb hMatch
    ?_ k e he a b ?_ j hjk
  · intro l
    obtain ⟨H, hs, hAction, hJ, hJsmall, hV, hVbound⟩ := hShell l
    exact ⟨H, hs, lastMode_outerShell_chartRadius_lt_pi _ l, hSelf l, hBranch l,
      hAction, hJ, hJsmall, hV, hVbound⟩
  · intro l hl
    refine hMass T hT (c₁ := c₁) (cΓ := cΓ) hκ hκcap hρ ?_ e he a b hl.le
    intro n
    obtain ⟨H, _, _, hJ, hJsmall, _, _⟩ := hShell n
    rw [← hPres n]
    exact ⟨hShells ▸ H, hSelf n, hBranch n, (hInv n).trans (by norm_num), hJ, hJsmall⟩

/-- The common-cap identity specialized to one matched physical trajectory. -/
theorem p8YPhysical_memory_eq_unitMatrix_of_projectedOperators
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) :
    ∃ cap > (0 : ℝ), ∀ {κ ρ κFlow ρFlow K C c₁ cΓ M : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    ∀ (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
    O.FlowIsCausal → O.toProduction.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    T.history = O.flow.history → 50 * Real.sqrt cΓ ≤ ρ →
    (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2 → 0 ≤ M →
    let D := T.native
    let J := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
    (∀ j, let s := infraredScale D.shell j
      let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j) ∧ s ≤ 1 ∧
      (sourceRGActionSetoid D j).r (J j) V ∧
      (J j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((J j).normAt κ ρ s).toReal ≤ 1 / 2 ∧
      V.FiniteAt κ ρ s ∧ (V.normAt κ ρ s).toReal ≤ M * O.dBeta) →
    ∃ (P : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (carry : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
    ‖P‖ ≤ 1 ∧ (∀ j, ‖carry j‖ ≤ 289 / 512) ∧
    (∀ κ' ρ' s' (U : SourceRGRawKernel) (v : SourceRGRawSourceSpace),
      let W := sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s'
      (∀ i, v i = (W i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P v i = (W i : ℂ) * sourceRGRawExteriorProject U (2 * i.1 + 2) i.2.1 i.2.2) ∧
    (∀ j (v : SourceRGRawSourceSpace) (U : SourceRGRawKernel),
      let W := fun n => sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell n)
      (∀ i, v i = (W j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (W (j + 1) i : ℂ) *
        sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2) ∧
    ∀ (op : ∀ j, HmsosSampledOneSourceShellOperators D O.toProduction κ ρ C j)
      (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace),
    (∀ j γ, S.α j γ = (op j).branchLocal (γ, 0)) →
    (∀ j γ, S.c j γ = P ((op j).branchRemainder (γ, 0))) →
    (∀ j v, S.t j v = carry j v + P ((op j).selfRemainder v + (op j).branchRemainder (0, v))) →
    (∀ j v, S.b j v = (op j).selfLocal v + (op j).branchLocal (0, v)) →
    ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
    ∀ u v, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u v =
      (packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k e (u, v) (a, b) := by
  obtain ⟨cap, hcap, h⟩ := p8YPhysical_memory_eq_unitMatrix_of_projectedOperators_uniform
  exact ⟨cap, hcap, h T hT⟩

end TiltedIsing.Impl.RG
