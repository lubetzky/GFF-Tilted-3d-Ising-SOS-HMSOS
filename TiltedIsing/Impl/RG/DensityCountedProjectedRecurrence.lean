-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCountedProjectedReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMember
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractionAssembly

/-! # The centered physical readout solves the counted projected recursion -/

public section

namespace TiltedIsing.Impl.RG

local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- Start the centered contraction from the actual seed and keep the
prescribed carry and exterior-projected maps at every step. -/
theorem HmsosSampledOneSourceShellOperators.projectedFlow_solves_of_centeredProjection
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ C Cseed : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    (P : X →L[ℂ] X) (carry : ℕ → X →L[ℂ] X)
    (hCarry : ∀ j (v : X) (U : SourceRGRawKernel),
      let weight := fun n => sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell n)
      (∀ i, v i = (weight j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (weight (j + 1) i : ℂ) *
        sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2)
    (A : HmsosSampledOneSourceProjectedBlocksAt D O δ₀ a 0 κ ρ C)
    (hL : ∀ j, A.selfLocal j = (op j).selfLocal) (hB : ∀ j, A.branchLocal j = (op j).branchLocal)
    (hS : ∀ j, A.selfRemainder j = P.comp (op j).selfRemainder)
    (hT : ∀ j, A.branchRemainder j = P.comp (op j).branchRemainder)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hζ : ∀ j, O.prescribedHistory.normalization j ≠ 0)
    (hδ : ∀ j n α x, DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀
        j (t • a) n α x) 0)
    (hDeriv : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j) :
    let U j := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    (∀ j k α, Summable (U j (2 * k + 2) α)) → SourceRGRawExteriorField (U 0) →
    ∀ init : HmsosSampledOneSourceInitialAt D κ ρ Cseed O.dBeta (U 0),
    ∃ R : ∀ j, HmsosSampledOneSourceChartAt D j κ ρ (U j),
      (R 0).state = init.state ∧
      (HmsosSampledOneSourceShellOperators.projectedFlow op P carry).Solves
        (coefficientRgPhysicalSourceReadout D O δ₀ a) (fun j => (R j).state) ∧
      CoefficientRgPhysicalSourceReadoutInputs D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ a := by
  intro U hRows hExt init
  let Uc (j : ℕ) : SourceRGRawKernel := fun n α x => U j n α (fun l => x l + (0 : ℤ × ℤ))
  have hCenter (j : ℕ) : Uc j = U j := by funext n α x; simp only [Uc, add_zero]
  let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
  let ζ := O.prescribedHistory.normalization
  let chart j := HmsosSampledOneSourceChartAt D j κ ρ (Uc j)
  obtain ⟨R₀, hR₀⟩ := hmsosSampledOneSourceChartAt_of_exactCoordinates D 0 hκ hρ (Uc 0)
    init.state ((hCenter 0).symm ▸ hExt) ((hCenter 0).symm ▸ init.state_coord)
  let branch (j : ℕ) (R : chart j) :=
    A.selfRemainder j R.state + A.branchRemainder j (Γ j, R.state)
  let step (j : ℕ) (R : chart j) : chart (j + 1) := by
    let B := sourceRGRawNormalize (ζ j) (sourceRGRawMarkedContraction
      (sourceRGPairing D O.normalizedShells j)
      (JetKernel.recenterSource
        (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j) 0).value (Uc j))
    let K := (A.projected j R).2.choose
    obtain ⟨hPair, hCoord, hExt, hDegree⟩ := (A.projected j R).2.choose_spec
    have h :=
      hmsosSampledSourceCenteredPairingAt_succ_of_exteriorContractedRepresentative
        D j (ζ j) (Uc j) R.representative B K R.pairing hPair κ ρ (carry j R.state) (branch j R)
        (hCarry j _ _ R.coordinate) hCoord R.exterior hExt R.positive_even hDegree
    have hstep : Uc (j + 1) = sourceRGRawAdd (sourceRGRawNormalize (ζ j) (Uc j)) B := by
      have he := sourceRGRawOneSource_centered_succ_of_contractedDerivative D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ a j 0 (hδ j) (hDeriv j)
      change Uc (j + 1) = _ at he
      rw [he]
      funext n α x
      simp only [B, Uc, U, ζ, sourceRGRawNormalize, sourceRGRawAdd, mul_add]
    exact ⟨carry j R.state + branch j R, sourceRGRawAdd (sourceRGRawNormalize (ζ j) R.representative) K,
      h.2.1, hstep.symm ▸ h.1, h.2.2.1, h.2.2.2⟩
  let R : ∀ j, chart j := Nat.rec R₀ step
  let W (j : ℕ) : HmsosSampledOneSourceChartAt D j κ ρ (U j) := hCenter j ▸ R j
  have hCast {j : ℕ} {U₁ U₂ : SourceRGRawKernel} (h : U₁ = U₂)
      (Z : HmsosSampledOneSourceChartAt D j κ ρ U₁) :
      (h ▸ Z : HmsosSampledOneSourceChartAt D j κ ρ U₂).state = Z.state := by
    subst U₂
    rfl
  have hState (j : ℕ) : (W j).state = (R j).state := hCast (hCenter j) (R j)
  have hRead := coefficientRgPhysicalSourceReadoutInputs_of_summableRows D O δ₀ a hζ
    (hδ 0) hDeriv (fun j => hRows j 0)
  refine ⟨W, (hState 0).trans hR₀, ?_, hRead⟩
  intro j
  let S := HmsosSampledOneSourceShellOperators.projectedFlow op P carry
  change Γ (j + 1) = S.ζ j • Γ j + S.α j (Γ j) + S.b j (W j).state ∧
    (W (j + 1)).state = S.c j (Γ j) + S.t j (W j).state
  rw [hState j, hState (j + 1)]
  have hPair : (Γ j, (R j).state) = (Γ j, 0) + (0, (R j).state) := by simp
  have hLocal := (A.projected j (R j)).1
  rw [hL j, hB j] at hLocal
  have hΓ : Γ (j + 1) = (ζ j)⁻¹ • Γ j +
      ((op j).selfLocal (R j).state + (op j).branchLocal (Γ j, (R j).state)) := by
    rw [← hLocal]
    funext w w'
    simpa only [Γ, ζ, coefficientRgPhysicalSourceReadout, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add] using coefficientRgPhysicalSourceReadout_succ_of_inputs
      D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ a hRead j w w'
  constructor
  · rw [hΓ, hPair, map_add]
    simp only [S, HmsosSampledOneSourceShellOperators.projectedFlow, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, add_apply, ζ]
    abel
  · change carry j (R j).state + branch j (R j) = _
    simp only [S, branch, hS, hT, HmsosSampledOneSourceShellOperators.projectedFlow,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, add_apply, map_add]
    rw [hPair, map_add, map_add]
    abel

end TiltedIsing.Impl.RG
