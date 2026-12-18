-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.Reference.PositionOrdinaryFiniteVacuum
import TiltedIsing.Impl.Reference.PositionTorusTrack
import Mathlib.Tactic

/-! # Uniform log guards for the selected marked shell -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A coupling-uniform ordinary input budget and the preceding vacuum guards
supply the vacuum and log inputs of the finite marked transfer, after a
period threshold at the fixed depth. -/
theorem selectedNativeColumnVacuumLog_of_uniformReceivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < δ ∧
    ∀ i (r κ ρ e : ℝ), r ≤ δ → 0 ≤ κ → 20 * Real.sqrt Γ ≤ ρ →
      θ * e ≤ 1/2 →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ u, SelectedOrdinaryUniformReceivingRows D r κ ρ e u →
      (∀ g ∈ ball (0 : ℂ) r, ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, nativeReceivingVacuum D g L j ≠ 0) →
      ∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (nativePositionTorusTrackTarget D g 1 0 j L 0)) n)‖) := by
  obtain ⟨θ, Γ, δ, L₀, hθ, hΓ, hδ, hVac⟩ := selectedPositionOrdinaryVacuum_succ_of_finiteMass P
  refine ⟨θ, Γ, δ, hθ, hΓ, hδ, ?_⟩
  intro i r κ ρ e hr hκ hρ he D c u hRows hz hPrev j
  have hVacPrefix : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range j,
      ∀ g ∈ ball (0 : ℂ) r, nativeReceivingVacuum D g L k ≠ 0 := by
    rw [eventually_all_finset]
    exact fun k _ => hPrev k
  have hΓρ : 16 * Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg Γ)).trans hρ
  let base := nativePositionOrdinaryTrackSeedLabels
  let R := ((2 : ℝ)^j)⁻¹
  let labels := (nativePositionTrackLabels base j).2
  have hDirs := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
  filter_upwards [hRows j, hVacPrefix, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop L₀] with L hRowsL hPrefix hL hLarge g hg
  let T := c/2*L
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  have hRT : 0 < R*T := mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨hRT⟩
  let U := nativePositionTorusTrack base D g 0 (u g) j L
  have hM : nativeJetFamilyMass (labels.degree 0) T κ ρ R R (labels.directions 0)
      (U 0) ≤ ENNReal.ofReal e := by
    have h := (hRowsL g hg).1
    rw [nativeJetFamilyMassAt, dite_eq_left hRT] at h
    exact h
  have hE : ENNReal.ofReal θ * nativeJetFamilyMass (labels.degree 0) T κ ρ R R
      (labels.directions 0) (U 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl hM).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    exact (ENNReal.ofReal_le_ofReal he).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp)
  have hp k (hk : k < j) := hPrefix k (Finset.mem_range.mpr hk) g hg
  have hRead (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
      (hmask : ∀ Y, read (nativeReceivingLowModeProjection c L j Y) = read Y) :
      HasSum (fun l => read (nativeSuccessorPairedJetWord c L T
        (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        (labels.colors 0 l) (labels.directions 0 l) (U 0 l)))
        (read (nativeReceivingLowModeProjection c L j
          (nativePositionTorusTrackTarget D g 1 0 j L 0))) :=
    (hRowsL g hg).2 hT read hmask
  obtain ⟨hUV, hLog, _⟩ := @hVac i j g L hLarge hL
    ((mem_ball_zero_iff.mp hg).trans_le hr) ((hz g hg j).trans (by norm_num))
    κ ρ hκ hΓρ inferInstance inferInstance _ labels U hDirs
    (by simpa only [nativePositionTorusTrackTarget, ite_true, zero_add] using hRead)
    hp hE
  refine ⟨hUV, hp, ?_⟩
  simpa only [nativePositionTorusTrackTarget, ite_true, zero_add] using hLog

end TiltedIsing.Impl.Reference.Packet7R1
