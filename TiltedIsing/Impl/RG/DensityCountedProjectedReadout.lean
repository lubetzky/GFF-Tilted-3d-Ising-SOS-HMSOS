-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCountedProjectedBlocks
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractedRows
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalLocalProjection
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalRemainderProjection

/-! # Physical singleton readout for a fixed shell projection -/

public section

namespace TiltedIsing.Impl.RG

local notation "X" => SourceRGRawSourceSpace

private theorem sourcePhase_at_origin (p : Fin 2 → ℝ × ℝ) (v : X) :
    sourceRGRawSourcePhaseIsometry p 0 v = v := by
  apply Subtype.ext
  funext i
  change v i * renormalizedLatticeCharacter _ 0 = v i
  simp [renormalizedLatticeCharacter, rgIntegerDisplacement, sourceMomentumDot]

private theorem localPhase_at_origin (p : Fin 2 → ℝ × ℝ) (v : Fin 2 → Fin 2 → ℂ) :
    sourceRGRawLocalPhaseIsometry p 0 v = v := by
  funext a b
  change v a b * renormalizedLatticeCharacter _ 0 = v a b
  simp [renormalizedLatticeCharacter, rgIntegerDisplacement, sourceMomentumDot]

set_option backward.isDefEq.respectTransparency false in
/-- The counted maps read the centered physical singleton using the specified
exterior projection. These are the same maps used for the primitive units. -/
theorem HmsosSampledOneSourceShellOperators.projectedAt_of_centeredRows
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M C : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (P : X →L[ℂ] X) (hPnorm : ‖P‖ ≤ 1)
    (hP : ∀ κ' ρ' s' (U : SourceRGRawKernel) (v : X),
      let weight := sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s'
      (∀ i, v i = (weight i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, P v i = (weight i : ℂ) * sourceRGRawExteriorProject U (2 * i.1 + 2) i.2.1 i.2.2)
    (hCausal : O.FlowIsCausal) (hNorm : O.HasCausalNormalization K)
    (hNormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hDegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hSmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (hδ : ∀ j n α x, DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀
        j (t • a) n α x) 0)
    (hDeriv : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j)
    (hShell : ∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (hs : ∀ j, infraredScale D.shell j ≤ 1)
    (hCut : ∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    (hReserve : ∀ j, Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) +
      Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hV : ∀ j, let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt κ ρ (infraredScale D.shell j) ∧
        (V.normAt κ ρ (infraredScale D.shell j)).toReal ≤ M * O.dBeta) :
    let U j := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    (∀ j, SourceRGRawExteriorField (U j)) →
    (∀ j k α, Summable (U j (2 * k + 2) α)) →
    (∀ j, Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z * ‖U j z.1 z.2.1 z.2.2‖) →
    ∃ A : HmsosSampledOneSourceProjectedBlocksAt D O δ₀ a 0 κ ρ C,
      (∀ j, A.selfLocal j = (op j).selfLocal) ∧ (∀ j, A.branchLocal j = (op j).branchLocal) ∧
      (∀ j, A.selfRemainder j = P.comp (op j).selfRemainder) ∧
      (∀ j, A.branchRemainder j = P.comp (op j).branchRemainder) := by
  intro U hExt hRows hMass
  have hProjected {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (L : Y →L[ℂ] X) {b : ℝ} (hL : ‖L‖ ≤ b) : ‖P.comp L‖ ≤ b :=
    (ContinuousLinearMap.opNorm_comp_le P L).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hPnorm).trans hL)
  refine ⟨{
    selfLocal := fun j => (op j).selfLocal
    selfRemainder := fun j => P.comp (op j).selfRemainder
    branchLocal := fun j => (op j).branchLocal
    branchRemainder := fun j => P.comp (op j).branchRemainder
    self_quadratic := ?_
    self_bound := fun j => ⟨(op j).self_norm.1, hProjected _ (op j).self_norm.2⟩
    branch_bound := fun j => ⟨(op j).branch_norm.1, hProjected _ (op j).branch_norm.2⟩
    projected := ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro j v hv
    obtain ⟨hLocal, hRem⟩ := (op j).self_zero v hv
    exact ⟨hLocal, by rw [ContinuousLinearMap.comp_apply, hRem, map_zero]⟩
  intro j Uj Uc V g ζ Γ R
  have hCentered : Uc = U j := by
    funext n α x
    change U j n α (fun l => x l + 0) = U j n α x
    simp only [add_zero]
  have hLocal := hmsosSampledOneSourcePhysicalLocalProjection_of_centeredPairing O hCausal hNorm hNormSmall j
    hρ hDegree hSmall hM (hShell j) 0 (U j) R.representative R.state (hExt j) R.exterior R.positive_even
    (hRows j) R.pairing (hs j) (hV j).1 (hV j).2 (hReserve j)
    (by simpa only [add_zero] using hMass j) R.coordinate
    (op j).selfLocal (op j).branchLocal (op j).self_local_sum (op j).branch_local_sum
  refine ⟨?_, ?_⟩
  · change (O.prescribedHistory.normalization j)⁻¹ •
        sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value (U j)) =
      (op j).selfLocal R.state + (op j).branchLocal (sourceRGRawBilinearReadout (U j), R.state)
    simpa only [sourceRGRawTransportSelfLocal, sourceRGRawTransportBranchLocal,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.coe_prodMap', Prod.map_apply, neg_zero, sourcePhase_at_origin, localPhase_at_origin] using hLocal
  obtain ⟨hB, hBrow⟩ := hmsosSampledOneSourceContractedStep_rows_and_exterior D O δ₀ a 0 j
    (hδ j) (hDeriv j) (hExt j) (hExt (j + 1)) (hRows j) (hRows (j + 1))
  obtain ⟨W, hW, hWCoord, hWExt, hWDeg⟩ :=
    hmsosSampledOneSourcePhysicalRemainderProjection_of_centeredPairing O hCausal hNorm hNormSmall j
      hκ hρ hDegree hSmall hM (hCut j) (hShell j) 0 Uc R.representative R.state
      (hCentered.symm ▸ hExt j) R.exterior R.positive_even (hCentered.symm ▸ hRows j)
      P hP R.pairing (hs j) (hV j).1 (hV j).2 (hReserve j)
      (hCentered.symm ▸ hMass j) R.coordinate hB hBrow
      (op j).selfRemainder (op j).branchRemainder (op j).contact (op j).column (op j).self_rem_sum
      (op j).branch_contact (op j).branch_nonmarginal (op j).branch_quadratic (op j).branch_rem_sum
  refine ⟨W, hW, fun i => ?_, hWExt, hWDeg⟩
  have hRead : sourceRGRawBilinearReadout Uc = Γ := congrArg sourceRGRawBilinearReadout hCentered
  rw [← hWCoord i, neg_zero, sourcePhase_at_origin, sourcePhase_at_origin,
      localPhase_at_origin, hRead, map_add]
  rfl

end TiltedIsing.Impl.RG
