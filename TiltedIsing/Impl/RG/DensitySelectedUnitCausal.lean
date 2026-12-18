-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
public import TiltedIsing.Impl.RG.DensitySelectedOrdinaryAction

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Packet3 Transfer Weak51 Weak51.FiniteWindow.TwoRun

/-- The fixed causal flow and the physical Item 5 prefix use the same
pairing and divisor. The physical ordinary input is read from that
prefix at the same shell. -/
theorem p8YPhysical_shellInputs_of_causalFlow
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κFlow ρFlow : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hHistory : T.history = O.flow.history) (j : ℕ) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    B.paired j = sourceRGPairing T.native O.normalizedShells j ∧
    B.sourcePrepared j [] =
      (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j).value ∧
    1 + B.outgoing j = O.prescribedHistory.normalization j ∧
    (B.history (j + 1)).2 = B.outgoing j := by
  obtain ⟨_, _, _, _, _, hHist, _, _, hShell, hPrescription, _⟩ := hCausal
  have hSame := hHistory.trans hHist
  have hShells : O.normalizedShells = T.shells := by
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hSame]
    exact hShell
  have hPres : O.prescribedHistory = T.prescription := by
    unfold Packet8NativeTrajectoryAt.prescription Packet8NativeTrajectoryAt.normalization
    rw [hSame]
    exact hPrescription
  intro B
  rw [hShells, hPres]
  obtain ⟨hJ, hOut, hNext⟩ := p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j
  exact ⟨(p8YPhysical_state_of_isMatched T hT j).2, hJ, hOut, hNext⟩

/-- One spatial cap and degree weight control the full disc mass of every
unit birth and its receiving suffix across the selected family. The
ordinary-action bounds use those same weights. -/
theorem Packet8SelectedCausalFlowCapsAlong.unitDiscMassUniform
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {P : P188.Selection F W support} (h : Packet8SelectedCausalFlowCapsAlong P) :
    ∃ (C : JetFlowConstants) (cPlanar κ₀ : ℝ), 0 < cPlanar ∧ 0 < κ₀ ∧ κ₀ ≤ C.κ ∧
    Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cPlanar / C.ρ) ≤ 1 ∧ 50 * Real.sqrt cPlanar ≤ C.ρ ∧
    P188.Along P (fun _ T =>
      let D := T.native
      let s := infraredScale D.shell
      let input := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
      let bulk := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
      ∀ j {κ : ℝ}, 0 ≤ κ → κ ≤ C.κ →
        s j ≤ 1 ∧ SourceRGShellBounds D j κ C.c₁ cPlanar (T.shells j) ∧
        (input j).FiniteAt κ C.ρ (s j) ∧ (bulk j).FiniteAt κ C.ρ (s j) ∧
        C.c₁ / cPlanar * ((input j).normAt κ C.ρ (s j)).toReal ≤ 1 / 2 ∧
        C.c₁ / cPlanar * ((bulk j).normAt κ C.ρ (s j)).toReal ≤ 1 / 2 ∧
        ‖(T.prescription.normalization j)⁻¹‖ ≤ 17 / 16 ∧
        (sourceRGActionSetoid D j).r (input j) (bulk j)) ∧
    P188.Along P (fun _ T =>
      let B := (packet8NativeRunYPhysical T).toPrimitive
      ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
        ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
        let U := (B.withUnitSource k e a b).sourcePrepared j [e]
        SourceRGRawExteriorField U ∧
        Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ C.ρ (infraredScale T.native.shell j) 0 z *
            ‖U z.1 z.2.1 z.2.2‖) := by
  obtain ⟨C, cPlanar, hPlanar, hReserve, hDegree, hOrd⟩ := h.ordinaryAction
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMatched⟩ := h
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hGram : Real.sqrt cPlanar / C.ρ ≤ 1 / 50 :=
    (div_le_iff₀ hρ).mpr (by linarith only [hDegree])
  obtain ⟨cap, hCap, hDisc⟩ := p8YPhysical_unitDiscMass_of_shellBounds_uniform
  refine ⟨C, cPlanar, min cap C.κ, hPlanar, lt_min hCap C.κ_pos, min_le_right ..,
    hReserve, hDegree, hOrd, ?_⟩
  filter_upwards [hOrd, hMatched] with β hOrd hMatched
  intro hstart ξ i sites B
  let T := P188.run P β hstart ξ i sites
  obtain ⟨hT, _⟩ := hMatched hstart ξ i sites
  intro κ hκ hκ₀
  apply hDisc T hT hκ (hκ₀.trans (min_le_left ..)) hρ
  intro j
  obtain ⟨_, hShell, hJ, _, hSmall, _, hZ, _⟩ :=
    hOrd hstart ξ i sites j hκ.le (hκ₀.trans (min_le_right ..))
  have hSqrt : Real.sqrt (‖(T.prescription.normalization j)⁻¹‖ / 2) ≤ 3 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hZ]⟩
  exact ⟨hShell, by linarith only [hSqrt, hGram], by linarith only [hSqrt, hGram],
    hZ.trans (by norm_num), hJ, hSmall⟩

/-- The family cap also supplies the memberwise disc-mass conclusion. -/
theorem Packet8SelectedCausalFlowCapsAlong.unitDiscMass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {P : P188.Selection F W support} (h : Packet8SelectedCausalFlowCapsAlong P) :
    ∃ C : JetFlowConstants, P188.Along P (fun _ T =>
      let B := (packet8NativeRunYPhysical T).toPrimitive
      ∃ κ₀ > (0 : ℝ), ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
        ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
        let U := (B.withUnitSource k e a b).sourcePrepared j [e]
        SourceRGRawExteriorField U ∧
        Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ C.ρ (infraredScale T.native.shell j) 0 z *
            ‖U z.1 z.2.1 z.2.2‖) := by
  obtain ⟨C, _, cap, _, hcap, _, _, _, _, hMass⟩ := h.unitDiscMassUniform
  refine ⟨C, ?_⟩
  filter_upwards [hMass] with β hβ
  intro hstart ξ i sites
  exact ⟨cap, hcap, hβ hstart ξ i sites⟩

end TiltedIsing.Impl.RG
