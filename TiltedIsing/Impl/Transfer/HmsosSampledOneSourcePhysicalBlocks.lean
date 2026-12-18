-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractedRows
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalLocalProjection
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalRemainderProjection
import Mathlib.Tactic

/-! # Physical one-source blocks from the counted shell operators -/

public section

namespace TiltedIsing.Impl.RG

local notation "E" => (Fin 2 → Fin 2 → ℂ)
local notation "X" => SourceRGRawSourceSpace

/-- The raw signed shell maps with the series specifications of their
columns. The common bound is fixed across the chart and does not
depend on the marked input. -/
structure HmsosSampledOneSourceShellOperators
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (κ ρ C : ℝ) (j : ℕ) where
  selfLocal : X →L[ℂ] E
  selfRemainder : X →L[ℂ] X
  branchLocal : (E × X) →L[ℂ] E
  branchRemainder : (E × X) →L[ℂ] X
  contact : Fin 2 → Fin 2 → Bool → X
  column : SourceRGRawSourceIndex → X
  self_norm : ‖selfLocal‖ ≤ C ∧ ‖selfRemainder‖ ≤ 1 / 64
  branch_norm : ‖branchLocal‖ ≤ C * O.dBeta ∧ ‖branchRemainder‖ ≤ C * O.dBeta
  self_zero : ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → selfLocal v = 0 ∧ selfRemainder v = 0
  self_local_sum :
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    ∀ v, HasSum (fun i => v i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) (selfLocal v)
  self_rem_sum :
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    ∀ v k, HasSum (fun i => v i * sourceRGRawSelfRemainderColumn g ζ κ ρ s i k) (selfRemainder v k)
  branch_local_sum :
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    ∀ γ v, HasSum (fun i => v i • hmsosSampledSourceLocalRemainderColumn g ζ κ ρ s V.value i)
      (branchLocal (γ, v) - ∑ a, ∑ b, γ a b • hmsosSampledSourceLocalContactColumn g ζ V.value a b)
  branch_contact :
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    ∀ a b r, HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s V.value
      (sourceRGRawContactColumn (sourceRGRawBlackWhiteContactOrder a b r)) (contact a b r)
  branch_nonmarginal :
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    ∀ i, i.1 + jetWordOrder i.2.1 ≠ 0 → HmsosSampledSourceUncenteredBranchColumn g ζ κ ρ s
      V.value (sourceRGRawWeightedCoordinateKernel κ ρ s i) (column i)
  branch_quadratic :
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    ∀ (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ), jetWordOrder α = 0 → x ≠ 0 →
      HmsosSampledSourceQuadraticBranchColumn D j g ζ κ ρ V.value
        (sourceRGRawWeightedCoordinateKernel κ ρ s ⟨0, α, x⟩) (column ⟨0, α, x⟩)
  branch_rem_sum : ∀ γ v, HasSum (fun i => v i • column i)
    (branchRemainder (γ, v) - ∑ a, ∑ b, γ a b • (contact a b false - contact a b true))

private theorem sourceRG_remainder_comp_bound
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (Q : X →L[ℂ] X) (hQ : ‖Q‖ ≤ 1) (T : Y →L[ℂ] X)
    (L : Y →L[ℂ] Y) (hL : ∀ y, ‖L y‖ = ‖y‖) :
    ‖Q.comp (T.comp L)‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro y
  change ‖Q (T (L y))‖ ≤ _
  calc
    _ ≤ ‖Q‖ * ‖T (L y)‖ := Q.le_opNorm _
    _ ≤ ‖T (L y)‖ := mul_le_of_le_one_left (norm_nonneg _) hQ
    _ ≤ ‖T‖ * ‖L y‖ := T.le_opNorm _
    _ = _ := by rw [hL]

set_option backward.isDefEq.respectTransparency false in
/-- The bounded shell operators give both projected actions for the
running one-source derivative. Their bounds survive the change of
origin and the exterior projection, so the fixed constants work on
every scale of the selected member (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceProjectedBlocks_of_shellOperators
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow K κ ρ c₁ cΓ M C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (u : ℤ × ℤ)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) (hM : 0 ≤ M)
    (hop : ∀ j, Nonempty (HmsosSampledOneSourceShellOperators D O κ ρ C j))
    (hδ : ∀ j n α x, DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀
        j (t • a) n α x) 0)
    (hderiv : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j) :
    let U (j : ℕ) := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    (∀ j, SourceRGRawExteriorField (U j)) →
    (∀ j k α, Summable (U j (2 * k + 2) α)) →
    (∀ j, Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z *
        ‖U j z.1 z.2.1 (fun l => z.2.2 l + u)‖)) →
    (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) →
    (∀ j, infraredScale D.shell j ≤ 1) →
    (∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi) →
    (∀ j, Real.sqrt (‖(O.prescribedHistory.normalization j)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ j, let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
      V.FiniteAt κ ρ (infraredScale D.shell j) ∧
        (V.normAt κ ρ (infraredScale D.shell j)).toReal ≤ M * O.dBeta) →
    Nonempty (HmsosSampledOneSourceProjectedBlocksAt D O δ₀ a u κ ρ C) := by
  classical
  intro U hUext hrows hU hShell hs hcut hreserve hV
  let A (j : ℕ) := Classical.choice (hop j)
  obtain ⟨P, hPnorm, hP⟩ := sourceRGRawExteriorProjection_exists
  let p := D.shell.p
  let phase := sourceRGRawSourcePhaseIsometry p (-u)
  let phaseLocal := sourceRGRawLocalPhaseIsometry p (-u)
  let out := sourceRGRawSourcePhaseIsometry p u
  let Q := P.comp out.toContinuousLinearMap
  have hQ : ‖Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖P (out v)‖ ≤ 1 * ‖v‖
    exact (P.le_opNorm _).trans (by
      rw [out.norm_map]
      exact mul_le_mul_of_nonneg_right hPnorm (norm_nonneg _))
  let input := phaseLocal.toContinuousLinearMap.prodMap phase.toContinuousLinearMap
  have hin (z : E × X) : ‖input z‖ = ‖z‖ := by
    change ‖(phaseLocal z.1, phase z.2)‖ = _
    rw [Prod.norm_def, phaseLocal.norm_map, phase.norm_map, ← Prod.norm_def]
  refine ⟨{
    selfLocal := fun j => sourceRGRawTransportSelfLocal p u (A j).selfLocal
    selfRemainder := fun j => Q.comp ((A j).selfRemainder.comp phase.toContinuousLinearMap)
    branchLocal := fun j => sourceRGRawTransportBranchLocal p u (A j).branchLocal
    branchRemainder := fun j => Q.comp ((A j).branchRemainder.comp input)
    self_quadratic := ?_
    self_bound := fun j => ⟨((sourceRGRawTransportLocal_norm_le p u (A j).selfLocal (A j).branchLocal).1.trans (A j).self_norm.1),
      (sourceRG_remainder_comp_bound Q hQ (A j).selfRemainder phase.toContinuousLinearMap phase.norm_map)
        |>.trans (A j).self_norm.2⟩
    branch_bound := fun j => ⟨((sourceRGRawTransportLocal_norm_le p u (A j).selfLocal (A j).branchLocal).2.trans (A j).branch_norm.1),
      (sourceRG_remainder_comp_bound Q hQ (A j).branchRemainder input hin).trans (A j).branch_norm.2⟩
    projected := ?_ }⟩
  · intro j v hv
    have hz (i : SourceRGRawSourceIndex) (hi : i.1 ≠ 0) : phase v i = 0 := by
      change v i * renormalizedLatticeCharacter (jetWordMomentum p i.2.1) (-u) = 0
      rw [hv i hi, zero_mul]
    obtain ⟨hL, hR⟩ := (A j).self_zero (phase v) hz
    refine ⟨?_, ?_⟩
    · change sourceRGRawLocalPhaseIsometry p u ((A j).selfLocal (phase v)) = _
      rw [hL, map_zero]
    · change Q ((A j).selfRemainder (phase v)) = _
      rw [hR, map_zero]
  intro j Uj Uc V g ζ Γ R
  obtain ⟨hVfin, hVbound⟩ := hV j
  refine ⟨hmsosSampledOneSourcePhysicalLocalProjection_of_centeredPairing O hflow hnorm hnormSmall j
    hρ hdegree hsmall hM (hShell j) u (U j) R.representative R.state (hUext j) R.exterior R.positive_even
    (hrows j) R.pairing (hs j) hVfin hVbound (hreserve j) (hU j) R.coordinate
    (A j).selfLocal (A j).branchLocal (A j).self_local_sum (A j).branch_local_sum, ?_⟩
  have hUc : SourceRGRawExteriorField Uc :=
    ⟨fun n α x π => (hUext j).1 n α (fun l => x l + u) π,
      fun n α x h => (hUext j).2 n α (fun l => x l + u) h⟩
  have hUcrow (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) : Summable (Uc (2 * k + 2) α) :=
    (hrows j k α).comp_injective (Equiv.addRight (fun _ : Fin (2 * k + 2) => u)).injective
  obtain ⟨hB, hBrow⟩ := hmsosSampledOneSourceContractedStep_rows_and_exterior D O δ₀ a u j
    (hδ j) (hderiv j) (hUext j) (hUext (j + 1)) (hrows j) (hrows (j + 1))
  obtain ⟨W, hPair, hCoord, hExt, hDeg⟩ :=
    hmsosSampledOneSourcePhysicalRemainderProjection_of_centeredPairing O hflow hnorm hnormSmall j
      hκ hρ hdegree hsmall hM (hcut j) (hShell j) u Uc R.representative R.state hUc R.exterior R.positive_even
      hUcrow P hP R.pairing (hs j) hVfin hVbound (hreserve j) (hU j) R.coordinate hB hBrow
      (A j).selfRemainder (A j).branchRemainder (A j).contact (A j).column (A j).self_rem_sum
      (A j).branch_contact (A j).branch_nonmarginal (A j).branch_quadratic (A j).branch_rem_sum
  refine ⟨W, hPair, fun i => ?_, hExt, hDeg⟩
  have hΓ : sourceRGRawBilinearReadout Uc = Γ :=
    funext fun w => funext fun w' => sourceRGRawBilinearReadout_translate (U j) u w w'
  rw [hΓ] at hCoord
  rw [← hCoord i]
  change (Q ((A j).selfRemainder (phase R.state)) +
      Q ((A j).branchRemainder (phaseLocal Γ, phase R.state))) i = _
  rw [← map_add]
  rfl

end TiltedIsing.Impl.RG
