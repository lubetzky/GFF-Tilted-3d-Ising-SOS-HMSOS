-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusRunGuards
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # The ordinary receiving step propagates the vacuum guards -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite receiving mass and masked rows give the scalar logarithm
and vacuum guards, with a UV period threshold independent of the coupling. -/
theorem selectedPositionOrdinaryVacuum_succ_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ d L₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (g : ℂ) (L : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let X L := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      L₀ ≤ L → 0 < L → ‖g‖ < d → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ ρ : ℝ, 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)]
        {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        (∀ X', read (nativeReceivingLowModeProjection c L j X') = read X') →
        HasSum (fun l : I 0 => read (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors 0 l) (labels.directions 0 l) (U 0 l)))
          (read (nativeReceivingLowModeProjection c L j (X L)))) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      ENNReal.ofReal θ * nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U 0) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
          packet7Gaussian g L N) ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (X L)) n)‖) ∧
        ∀ k < j+1, nativeReceivingVacuum D g L k ≠ 0 := by
  obtain ⟨Γ, θ, hΓ, hθ, hLog⟩ := selectedNativeVacuumLog_summable_of_labelledInput P
  obtain ⟨d, hd, L₀, hUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  refine ⟨θ, Γ, d, L₀, hθ, hΓ, hd, ?_⟩
  intro i j g L D c T R Q V X a hLarge hL hg hz κ ρ hκ hρΓ _ _ I labels U hDirs hRows hVac hSmall
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hFin : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R
      (labels.directions 0) (U 0) < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (ENNReal.inv_lt_top.mpr (by norm_num))) hSmall
  let (l : I 0) : IsFiniteMeasure (U 0 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ hρ hR
      (labels.positive 0 l) (labels.directions 0 l) (U 0 l) ((ENNReal.le_tsum l).trans_lt hFin)
  have hSum := summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0)
    c L (T L) κ ρ R j hκ hρ hR a (labels.colors 0) (labels.directions 0) hDirs (U 0) hFin
  have hRead := hasSum_maskedCoord_of_maskedReads c L j
    (fun l : I 0 => nativeSuccessorPairedJetWord c L (T L) a
      (labels.colors 0 l) (labels.directions 0 l) (U 0 l)) (X L) hRows
  have hVLog := hLog i g j hL hz κ ρ hκ hρΓ (labels.degree 0) (labels.positive 0)
    (labels.even 0) (labels.colors 0) (labels.directions 0) hDirs (U 0) hFin hSmall hSum hRead
  have hUVL := hUV i g hg.le L hLarge
  exact ⟨hUVL, hVLog, nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L j hUVL hVac hVLog⟩

end TiltedIsing.Impl.Reference.Packet7R1
