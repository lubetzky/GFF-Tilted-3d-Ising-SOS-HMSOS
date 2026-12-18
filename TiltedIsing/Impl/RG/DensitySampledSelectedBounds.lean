-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySampledOrdinaryBounds
public import TiltedIsing.Impl.RG.DensitySampledSeedReserve
import TiltedIsing.Impl.RG.JetKernelCalculusConstantDegreeFloor
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey

/-! # Common bounds for the selected sampled ordinary prefix -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

/-- A common disc and weights control the full ordinary inputs of the
selected sampled prefix, with the branching reserve used for one-source
disc mass. The chartwise estimates run on the selected native history. -/
theorem packet8Density_selectedSampledBulkBounds_of_linearHistory
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {cap r M : ℝ}
    (hcap : 0 < cap) (hr : 0 < r) (hM : 0 ≤ M)
    (hHistory : ∀ i (g : ℂ), ‖g‖ < r → ∀ j,
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧
        ‖packet7C3ComplexQuartic D j g‖ ≤ M * ‖g‖) :
    ∃ (C : JetFlowConstants) (d : ℝ), 0 < d ∧ C.κ ≤ cap ∧
      50 * Real.sqrt C.cΓ ≤ C.ρ ∧
      ∀ i (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let J := bulk D (selectedOrdinaryUVEndpoint P i) g
      ∀ j,
        let σ := infraredScale D.shell j
        ‖nativeStepRatio D g j‖ ≤ 1 / 201 ∧
        nativeDivisor D g j ≠ 0 ∧ ‖(nativeDivisor D g j)⁻¹‖ ≤ 17 / 16 ∧
        SourceRGShellBounds D j C.κ C.c₁ C.cΓ
          (criticalComplexShells D (nativeStepRatio D g) true j) ∧
        (J j).FiniteAt C.κ C.ρ σ ∧ (C.c₁ / C.cΓ) * ((J j).normAt C.κ C.ρ σ).toReal ≤ 1 / 2 := by
  classical
  let D := packet7C3SelectedChart P
  let I := 1 + 8 * |support|
  let L := 1 + 2 * |support|
  let S := 1 + s.val
  have hMap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ L := fun i =>
    (packet7C3SelectedChart_A_norm_le P i).2.trans (by dsimp [L]; linarith [le_abs_self support])
  have hInv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I := fun i =>
    (packet7C3SelectedChart_A_norm_le P i).1.trans (by dsimp [I]; linarith [le_abs_self support])
  have hScale : ∀ i, (D i).shell.dStar.val ≤ S := by
    intro i
    have h := packet7W4_selectedChart_infraredScale_zero P i
    change (D i).shell.dStar.val / (2 : ℝ)^0 = _ at h
    simp only [pow_zero, div_one] at h
    dsimp [S]
    linarith [s.property]
  obtain ⟨κs, c₁, cΓ, hκs, hc₁, hcΓ, hShell⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart D
      GMT17NativeShell.unitProfile GMT17Native.unitProfile_gevrey (fun _ => rfl)
      L I S (by dsimp [L]; positivity) (by dsimp [I]; positivity)
      (by dsimp [S]; positivity [s.property]) hMap hInv hScale
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨η, hη, hSeed⟩ := packet8Density_selectedOrdinarySeed_withSpatialReserve P
  obtain ⟨κc, hκc, hCalc⟩ := jetFlow_choose_calculus_constants_with_degreeFloor (50 * Real.sqrt cΓ)
  let κ : {v : ℝ // 0 < v} :=
    ⟨min κc (min η (min κs cap)), lt_min hκc (lt_min hη (lt_min hκs hcap))⟩
  obtain ⟨C, hCκ, hC₁, hCΓ, hρ, hCalc⟩ := hCalc κ (min_le_left ..) c₁ cΓ hc₁ hcΓ
  obtain ⟨R, B, hR, hB, hInit⟩ := hSeed C.ρ (zero_lt_one.trans_le C.rho_ge_one)
  have hBranch : (C.c₁ / C.cΓ) * C.inputRadius ≤ 1 / 2 := by
    have h := C.nonlinear_reserve
    change 8 * C.cR * (C.c₁ / C.cΓ) * (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀)
      * C.ε₀ ≤ (jetFlowDecay - (2 : ℝ)^(-(15 / 16 : ℝ))) / 2 at h
    have hRadius : 0 ≤ C.inputRadius := by
      simpa using jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
        (by norm_num) (by simp) 0
    have hMul := mul_le_mul_of_nonneg_right hCalc.cR_ge_one
      (mul_nonneg (div_nonneg C.c₁_pos.le C.cΓ_pos.le) hRadius)
    have hDecay : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hBase : 0 ≤ (2 : ℝ)^(-(15 / 16 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    dsimp only [JetFlowConstants.inputRadius] at hMul ⊢
    nlinarith only [h, hMul, hDecay, hBase]
  let ε := min C.ε₀ (1 / 201)
  have hε : 0 < ε := lt_min C.epsilon_pos (by norm_num)
  let d := min r (min R (ε / (1 + M + B / (3 * C.cS))))
  have hDen : 0 < 1 + M + B / (3 * C.cS) := by positivity [C.cS_pos]
  refine ⟨C, d, lt_min hr (lt_min hR (div_pos hε hDen)), ?_, (by simpa only [hCΓ] using hρ), ?_⟩
  · rw [hCκ]
    exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  intro i g hg G J
  have hgr : ‖g‖ < r := hg.trans_le (min_le_left ..)
  have hgR : ‖g‖ ≤ R := hg.le.trans ((min_le_right ..).trans (min_le_left ..))
  have hBudget : ‖g‖ * (1 + M + B / (3 * C.cS)) ≤ ε := (le_div_iff₀ hDen).1
    (hg.le.trans ((min_le_right ..).trans (min_le_right ..)))
  have hSeedNonneg : 0 ≤ B / (3 * C.cS) := by positivity [C.cS_pos]
  have hMε : M * ‖g‖ ≤ ε := by
    nlinarith only [hBudget, norm_nonneg g, mul_nonneg hSeedNonneg (norm_nonneg g)]
  have hAε : B * ‖g‖ ≤ 3 * C.cS * ε := by
    rw [mul_comm (3 * C.cS), ← div_le_iff₀ (show 0 < 3 * C.cS by positivity [C.cS_pos]),
      mul_comm B, mul_div_assoc]
    nlinarith only [hBudget, norm_nonneg g, mul_nonneg hM (norm_nonneg g)]
  have hz (j : ℕ) : ‖nativeStepRatio G g j‖ ≤ ε := (hHistory i g hgr j).1.trans hMε
  have hzSmall (j : ℕ) : ‖nativeStepRatio G g j‖ ≤ 1 / 201 := (hz j).trans (min_le_right ..)
  have hTree (j : ℕ) : SourceRGShellBounds G j C.κ C.c₁ C.cΓ
      (criticalComplexShells G (nativeStepRatio G g) true j) := by
    rw [hC₁, hCΓ]
    refine sourceRGShellBounds_kappa_mono (hShell i (nativeStepRatio G g) j
      ((hzSmall j).trans (by norm_num))) C.κ_pos.le ?_
    rw [hCκ]
    exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hInit' : (packet7C3SampledOrdinarySeed G (selectedOrdinaryUVEndpoint P i g)
      (1 + nativeStepRatio G g 0)).normAt C.κ C.ρ (infraredScale G.shell 0) ≤
        ENNReal.ofReal (B * ‖g‖) := by
    have hWeight : C.κ ≤ η := by
      rw [hCκ]
      exact (min_le_right ..).trans (min_le_left ..)
    refine (JetKernel.normAt_le_of_spatialWeight_le _ (div_nonneg G.shell.dStar.property.le (by positivity))
      hWeight).trans (hInit i g _ hgR ?_)
    simpa only [add_sub_cancel_left] using (hzSmall 0).trans (by norm_num : (1 : ℝ) / 201 ≤ 1 / 2)
  have hNorm := packet8Density_sampledBulk_normAt_le_of_flowBounds G
    (selectedOrdinaryUVEndpoint P i) g C ε (B * ‖g‖) hε.le (min_le_left ..)
    (mul_nonneg hB.le (norm_nonneg _)) hAε hInit' (fun j => (hTree j).1.2)
    (fun j K => hCalc.trim_bound G.shell j (coefficientRgReferenceSampler_valid G (j + 1)) _ K)
    (fun j => by simpa [packet7C3NativeOrdinaryHistory, nativeStepRatio] using hz (j + 1))
    (fun j => by
      simpa [packet7C3NativeOrdinaryHistory, JetLocalCoefficients.magnitude] using
        (hHistory i g hgr j).2.trans hMε) (hBranch.trans (by norm_num))
  intro j σ
  refine ⟨hzSmall j, nativeDivisor_ne_zero_of_stepRatio_le G g j ((hzSmall j).trans (by norm_num)),
    (nativeDivisor_inv_norm_le_of_smallStepRatio G g j (hzSmall j)).trans (by norm_num),
    hTree j, (hNorm j).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hRadius : 0 ≤ C.inputRadius := by
    simpa using jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hNorm j)
  rw [ENNReal.toReal_ofReal hRadius] at hReal
  exact (mul_le_mul_of_nonneg_left hReal (div_nonneg C.c₁_pos.le C.cΓ_pos.le)).trans hBranch

end TiltedIsing.Impl.Reference.Packet7R1
