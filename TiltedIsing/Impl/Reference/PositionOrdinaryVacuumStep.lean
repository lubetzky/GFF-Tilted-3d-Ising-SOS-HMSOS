-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusRunGuards
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # The ordinary receiving step propagates the vacuum guards -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary receiving comparison and the plane activity bound give
the scalar logarithm and vacuum guards for the next depth. -/
theorem selectedPositionOrdinaryVacuum_succ_of_receivingComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let X L := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖g‖ < d → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ ρ : ℝ, 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : ℝ → NativePositionWords labels) (Y : NativePositionWords labels),
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        (∀ X', read (nativeReceivingLowModeProjection c L j X') = read X') →
        haveI : Fact (0 < T L) := ⟨hT⟩
        HasSum (fun l : I 0 => read (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors 0 l) (labels.directions 0 l) (U L 0 l)))
          (read (nativeReceivingLowModeProjection c L j (X L)))) →
      (∀ᶠ L : ℝ in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U L 0 - Y 0)) atTop (𝓝 0) →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y 0) ≤
        ENNReal.ofReal (1/(8*θ)) →
      ∀ᶠ L : ℝ in atTop,
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
          packet7Gaussian g L N) ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (X L)) n)‖) ∧
        ∀ k < j+1, nativeReceivingVacuum D g L k ≠ 0 := by
  obtain ⟨Γ, θ, hΓ, hθ, hLog⟩ := selectedNativeVacuumLog_summable_of_labelledInput P
  obtain ⟨d, hd, L₀, hUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  refine ⟨θ, Γ, d, hθ, hΓ, hd, ?_⟩
  intro i g j D c T R Q V X a hg hz κ ρ hκ hρΓ I labels U Y hDirs hRows hVac hCmp hM
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSlots (l : I 0) : Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, labels.positive 0 l⟩⟩
  let ε := ENNReal.ofReal (1/(8*θ))
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hPrice := nativeJetFamilyMassAt_price_eventually_le_of_comparison (labels.degree 0)
    (labels.even 0) hSlots (labels.directions 0) T κ ρ ρ R hκ hρ.le le_rfl
    (fun L => U L 0) (Y 0) hCmp ε hε
  filter_upwards [hRows, hVac, hPrice, eventually_gt_atTop 0, eventually_ge_atTop L₀]
    with L hLRows hLVac hLPrice hL hLarge
  have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hL
  let : Fact (0 < T L) := ⟨hT⟩
  let : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
  have hm : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R (labels.directions 0)
      (U L 0) ≤ ε+ε := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left ((inferInstance : Fact (0 < R*T L)).out)]
      using hLPrice.trans (add_le_add hM le_rfl)
  have hFin := hm.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hSmall : ENNReal.ofReal θ * nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R
      (labels.directions 0) (U L 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ENNReal.ofReal θ * (ε+ε) := mul_le_mul' le_rfl hm
      _ = ENNReal.ofReal (1/4) := by
        dsimp [ε]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hθ.le]
        congr 1
        field_simp
        ring
      _ ≤ ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num [one_div]
  let (l : I 0) : IsFiniteMeasure (U L 0 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ hρ hR
      (labels.positive 0 l) (labels.directions 0 l) (U L 0 l) ((ENNReal.le_tsum l).trans_lt hFin)
  have hSum := summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0)
    c L (T L) κ ρ R j hκ hρ hR a (labels.colors 0) (labels.directions 0) hDirs (U L 0) hFin
  have hRead := hasSum_maskedCoord_of_maskedReads c L j
    (fun l : I 0 => nativeSuccessorPairedJetWord c L (T L) a
      (labels.colors 0 l) (labels.directions 0 l) (U L 0 l)) (X L) (hLRows hT)
  have hVLog := hLog i g j hL hz κ ρ hκ hρΓ (labels.degree 0) (labels.positive 0)
    (labels.even 0) (labels.colors 0) (labels.directions 0) hDirs (U L 0) hFin hSmall hSum hRead
  have hUVL := hUV i g hg.le L hLarge
  exact ⟨hUVL, hVLog, nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L j hUVL hLVac hVLog⟩

end TiltedIsing.Impl.Reference.Packet7R1
