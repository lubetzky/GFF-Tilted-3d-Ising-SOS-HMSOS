-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCountedProjectedForcing
public import TiltedIsing.Impl.RG.DensityCountedProjectedRecurrence
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContact
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceGrowth

/-! # Physical density flow inputs from the counted projection -/

public section

namespace TiltedIsing.Impl.RG

local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- Package the exact centered evolution and its free comparison for the
density consumer. All rows use the same projection and starting remainder. -/
theorem HmsosSampledOneSourceShellOperators.physicalFlowInputs_of_centeredEvolution
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ C Cseed Q K : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (op : ∀ j, HmsosSampledOneSourceShellOperators D O κ ρ C j)
    {proj : X →L[ℂ] X} {carry : ℕ → X →L[ℂ] X}
    (hProj : ‖proj‖ ≤ 1) (hCarry : ∀ j, ‖carry j‖ ≤ 289 / 512)
    (hCoord : ∀ j (v : X) (U : SourceRGRawKernel),
      let weight := fun n => sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell n)
      (∀ i, v i = (weight j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
      ∀ i, carry j v i = (weight (j + 1) i : ℂ) *
        sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2)
    (hCausal : O.FlowIsCausal) (hNorm : O.HasCausalNormalization K)
    (hNormSmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : O.dBeta ≤ 1) (hCold : C * O.dBeta ≤ 1 / 128)
    (hQ : 1 ≤ Q) (hQb : 2 * C ≤ Q) (hQs : Cseed ≤ Q) (hQi : C * Cseed ≤ Q)
    (hLocal : ‖coefficientRgPhysicalSourceReadout D O δ₀ a 0‖ ≤ Q) :
    let U j := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    let S := HmsosSampledOneSourceShellOperators.projectedFlow op proj carry
    ∀ (init : HmsosSampledOneSourceInitialAt D κ ρ Cseed O.dBeta (U 0))
      (R : ∀ j, HmsosSampledOneSourceChartAt D j κ ρ (U j)),
      (∀ j k α, Summable (U j (2 * k + 2) α)) →
      (R 0).state = init.state →
      S.Solves (coefficientRgPhysicalSourceReadout D O δ₀ a) (fun j => (R j).state) →
      ∃ free : ℕ → X, CoefficientRgPhysicalSourceFlowInputsAt D O δ₀ a κ ρ K Q
        (19 / 32) S (fun j => (R j).state) free := by
  intro U S init R hRows hInit hStep
  obtain ⟨free, hInitial, hDefect, hFree⟩ :=
    HmsosSampledOneSourceShellOperators.projectedFlow_freeDefect_of_seed op hProj hCoord
      hCausal hNorm hNormSmall hκ hρ.le init hQs hQi
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (op 0).self_norm.1
  have hCQ : C ≤ Q := (by linarith only [hC₀] : C ≤ 2 * C).trans hQb
  have hPrice := mul_le_mul_of_nonneg_right hCQ O.dBeta_pos.le
  have hBounds j := HmsosSampledOneSourceShellOperators.projectedFlow_bounds op hProj hCarry hd hCold j
  refine ⟨free, ⟨hCausal, hNorm, ⟨O.dBeta_pos.le, hd, hNormSmall.trans (by norm_num)⟩,
    ⟨hQ, by norm_num, sampledOneSourceRate_lt⟩, ?_, fun _ => rfl,
    hStep, hLocal, fun j => (hBounds j).1.trans hPrice,
    fun j => (hBounds j).2.2.1.trans hPrice, fun j => (hBounds j).2.1.trans hQb,
    fun j => (hBounds j).2.2.2, hInit.symm ▸ hInitial, hDefect, hFree⟩⟩
  refine ⟨0, fun j => ?_⟩
  exact sourceRGRawMarkedRepresentative_of_centeredPairing D j 0 (U j) (R j).representative
    hκ hρ (R j).state (R j).coordinate (hRows j)
    (by simpa only [HmsosSampledSourceCenteredPairingAt, add_zero] using (R j).pairing)

end TiltedIsing.Impl.RG
