-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCountedProjectedBlocks
public import TiltedIsing.Impl.RG.DensitySelectedCountedOperators
public import TiltedIsing.Impl.RG.DensitySelectedProjectedMemory
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMemorySplit
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceGrowth

/-! # Projected physical memory at the selected seed weights -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Packet3 Transfer Weak51.FiniteWindow.TwoRun
open scoped ENNReal

local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- Project the counted operators on the selected flow. The primitive unit
matrix reads the resulting memory, with the geometric bound at rate `2^{-3/4}`. -/
theorem Packet8CenteredOperatorReserve.projectedMemoryAlong_of_countedOperators
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support cap κCap : P188.Pos}
    (R : Packet8CenteredOperatorReserve support cap κCap)
    {P : P188.Selection F W support} (hScale : P.s.val ≤ cap.val)
    {C : JetFlowConstants} {B M K cPlanar Cp Cstep : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hK : 0 < K) (hPlanar : 0 < cPlanar) (hCp : 0 < Cp)
    (hGram : 50 * Real.sqrt cPlanar ≤ C.ρ) (hκ : R.κ.val ≤ C.κ)
    (hDegree : R.degreeFloor.val ≤ C.ρ) (hStep : 1 ≤ Cstep)
    (hCaps : P188.Along P fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hOps : P188.Along P fun d T =>
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
        O.initialInteraction = T.compensated ∧ O.FlowIsCausal ∧ T.history = O.flow.history ∧
        O.dBeta = d ∧ O.toProduction.HasCausalNormalization B ∧ B * d ^ 2 ≤ 1 / 32 ∧
        ∀ j, Nonempty (HmsosSampledOneSourceShellOperators T.native O.toProduction
          R.κ.val C.ρ Cstep j))
    (hRead : R.κ.val ≤ p8YPhysical_memory_eq_unitMatrix_of_projectedOperators_uniform.choose) :
    P188.Along P fun d T =>
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
        O.initialInteraction = T.compensated ∧ O.FlowIsCausal ∧ T.history = O.flow.history ∧
        O.dBeta = d ∧ O.toProduction.HasCausalNormalization B ∧ B * d ^ 2 ≤ 1 / 32 ∧
        d ≤ 1 ∧ Cstep * d ≤ 1 / 128 ∧
        ∃ (op : ∀ j, HmsosSampledOneSourceShellOperators T.native O.toProduction R.κ.val C.ρ Cstep j)
          (proj : X →L[ℂ] X) (carry : ℕ → X →L[ℂ] X),
        ‖proj‖ ≤ 1 ∧ (∀ j, ‖carry j‖ ≤ 289 / 512) ∧
        (∀ κ' ρ' s' (U : SourceRGRawKernel) (v : X),
          let weight := sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s'
          (∀ i, v i = (weight i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
          ∀ i, proj v i = (weight i : ℂ) * sourceRGRawExteriorProject U (2 * i.1 + 2) i.2.1 i.2.2) ∧
        (∀ j (v : X) (U : SourceRGRawKernel),
          let weight := fun n => sourceRGRawAnchoredRemainderWeight 0 R.κ.val C.ρ
            (infraredScale T.native.shell n)
          (∀ i, v i = (weight j i : ℂ) * U (2 * i.1 + 2) i.2.1 i.2.2) →
          ∀ i, carry j v i = (weight (j + 1) i : ℂ) *
            sourceRGRawNormalize (O.prescribedHistory.normalization j) U (2 * i.1 + 2) i.2.1 i.2.2) ∧
        let S := HmsosSampledOneSourceShellOperators.projectedFlow op proj carry
        (∀ j, ‖S.b j‖ ≤ 2 * Cstep ∧ ‖S.t j‖ ≤ 19 / 32) ∧
        (∀ j k, k ≤ j →
          ‖S.memory j k‖ ≤ max (2 * Cstep) ((2 * Cstep) ^ 2 / (19 / 32)) *
            d * Real.rpow 2 (-(3 / 4 : ℝ)) ^ (j - k)) ∧
        ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
          ∀ u v, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u v =
            (packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k e (u, v) (a, b) := by
  let d β := coefficientRgMovingScale P.B.val P.q.val β
  have hd : Tendsto d atTop (nhds 0) :=
    firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property
  have hSmallAction : Tendsto (fun β => C.c₁ / C.cΓ * (M * d β)) atTop (nhds 0) := by
    simpa only [mul_zero] using (hd.const_mul M).const_mul (C.c₁ / C.cΓ)
  have hSmallRead : Tendsto (fun β => R.c₁ / R.cΓ * (M * d β)) atTop (nhds 0) := by
    simpa only [mul_zero] using (hd.const_mul M).const_mul (R.c₁ / R.cΓ)
  have hSmallBranch : Tendsto (fun β => Cstep * d β) atTop (nhds 0) := by
    simpa only [mul_zero] using hd.const_mul Cstep
  have hFlow : Packet8SelectedCausalFlowCapsAlong P :=
    ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hCaps⟩
  filter_upwards [hCaps, hOps, R.shells P hScale hFlow,
    hd.eventually_le_const zero_lt_one,
    hSmallAction.eventually_le_const zero_lt_one,
    hSmallRead.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hSmallBranch.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 128)]
    with β hCaps hOps hCentered hd₁ hSmallA hSmallR hSmallB
  intro hb ξ i sites
  let T := P188.run P β hb ξ i sites
  obtain ⟨hMatched, hCap⟩ := hCaps hb ξ i sites
  obtain ⟨κFlow, ρFlow, O, hInitial, hCausal, hHistory, hAmplitude, hNorm, hCold, hOps⟩ :=
    hOps hb ξ i sites
  obtain ⟨_, _, _, hRows⟩ := hCentered hb ξ i sites
  have hOrdinary := hCap
  obtain ⟨_, hScale, _, _, _, _, hOrd⟩ := hOrdinary
  have hAmplitude' : O.toProduction.dBeta = d β := hAmplitude
  have hShells : O.normalizedShells = T.shells := by
    obtain ⟨_, _, _, _, _, hHist, _, _, hShells, _, _⟩ := hCausal
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hHist]
    exact hShells
  have hPres : O.prescribedHistory = T.prescription := by
    obtain ⟨_, _, _, _, _, hHist, _, _, _, hPres, _⟩ := hCausal
    unfold Packet8NativeTrajectoryAt.prescription Packet8NativeTrajectoryAt.normalization
    rw [hHistory.trans hHist]
    exact hPres
  have hd₀ : 0 ≤ d β := hAmplitude' ▸ O.toProduction.dBeta_pos.le
  have hMd : 0 ≤ M * d β := mul_nonneg hM.le hd₀
  have hData := p8YPhysical_memory_eq_unitMatrix_of_projectedOperators_uniform.choose_spec.2
    T hMatched (C := Cstep) (c₁ := R.c₁) (cΓ := R.cΓ) (M := M)
    R.κ.property hRead (zero_lt_one.trans_le C.rho_ge_one)
    O hCausal hNorm (by rw [hAmplitude]; exact hCold) hHistory (R.gram_degree.trans hDegree)
    (by rw [hAmplitude]; exact hSmallR) hM.le (fun j => by
      rw [hShells, hPres, hInitial, hAmplitude]
      let s := infraredScale T.native.shell j
      have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
      have hInput := ((PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j).normAt_le_of_spatialWeight_le
         (ρ := C.ρ) hs.le hκ).trans (hOrd j).1
      have hBulk := ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt_le_of_spatialWeight_le
         (ρ := C.ρ) hs.le hκ).trans (hOrd j).2
      have hToReal {n : ℝ≥0∞} (hn : n ≤ ENNReal.ofReal (M * d β)) : n.toReal ≤ M * d β :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hMd)
      exact ⟨(hRows j).1, hScale j,
        Packet8SelectedCausalFlowCaps.ordinaryActionAt hMatched hCap hMd hSmallA j,
        hInput.trans_lt ENNReal.ofReal_lt_top,
        (mul_le_mul_of_nonneg_left (hToReal hInput) (div_nonneg R.line_pos.le R.gram_pos.le)).trans hSmallR,
        hBulk.trans_lt ENNReal.ofReal_lt_top, hToReal hBulk⟩)
  obtain ⟨proj, carry, hProj, hCarry, hProjCoord, hCarryCoord, hEntry⟩ := hData
  let op j := Classical.choice (hOps j)
  let S := HmsosSampledOneSourceShellOperators.projectedFlow op proj carry
  have hBounds j := HmsosSampledOneSourceShellOperators.projectedFlow_bounds op hProj hCarry
    (hAmplitude'.symm ▸ hd₁) (hAmplitude'.symm ▸ hSmallB) j
  have hDouble : Cstep * d β ≤ 2 * Cstep * d β :=
    mul_le_mul_of_nonneg_right (by linarith only [hStep]) hd₀
  refine ⟨κFlow, ρFlow, O, hInitial, hCausal, hHistory, hAmplitude, hNorm, hCold, hd₁, hSmallB,
    op, proj, carry, hProj, hCarry, hProjCoord, hCarryCoord,
    fun j => ⟨(hBounds j).2.1, (hBounds j).2.2.2⟩, ?_, ?_⟩
  · intro j k hjk
    have hMem := S.memory_le_of_small_injection (C := 2 * Cstep) (r := 19 / 32)
      (by linarith only [hStep]) hd₀ (by norm_num)
      (fun l => (hBounds l).1.trans (hAmplitude'.symm ▸ hDouble))
      (fun l => (hBounds l).2.1)
      (fun l => (hBounds l).2.2.1.trans (hAmplitude'.symm ▸ hDouble))
      (fun l => (hBounds l).2.2.2) j k hjk
    refine hMem.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) sampledOneSourceRate_lt.le _) ?_)
    exact mul_nonneg ((by linarith only [hStep] : 0 ≤ 2 * Cstep).trans (le_max_left ..)) hd₀
  · exact hEntry op S (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end TiltedIsing.Impl.RG.Weak51
