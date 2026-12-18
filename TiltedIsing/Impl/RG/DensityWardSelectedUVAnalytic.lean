-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicUVWardCompactPlane
public import TiltedIsing.Impl.Reference.NativeUVCalibrationHolomorphy
import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.W4UniformChartBounds

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The calibrated ultraviolet term tested against two Fourier profiles
has a holomorphic plane limit on a disc common to the selected charts. -/
theorem selectedWardTestedUV_analytic_and_iteratedPlane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      ∀ (ω : Fin 2 → ℤˣ) (Jhat : Fin 2 → (ℝ × ℝ) → ℂ),
        (∀ k, HasCompactSupport (Jhat k)) →
        let φ p := Jhat 0 ((packet7C3Parameters D).chart (-p)) *
          Jhat 1 ((packet7C3Parameters D).chart p)
        Continuous φ → HasCompactSupport φ →
        ∃ uv : ℂ → ℂ, AnalyticOnNhd ℂ uv (ball 0 r) ∧
          ∀ g ∈ ball (0 : ℂ) r, Tendsto
            (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
              scalarPart (packet7C3WardZeroStopWeights D g L.val N (ω 0) (ω 1)
                (Jhat 0) (Jhat 1)).1.mixedLog) atTop (𝓝 (uv g)) := by
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  obtain ⟨d, hd, hCalibration⟩ := selectedNativeInitialCalibration_analyticOnNhd_on_disc P
  obtain ⟨δ, hδ, hGuard⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc
    (Icc lo (1/2)) isCompact_Icc (fun _ h => hlo.trans_le h.1) (s.val^2) (pow_pos s.property 2)
  obtain ⟨γ, hγ, hPlane⟩ :=
    packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum_with_analyticRaw (hi := 1/2) hlo
  let r := min d (min (δ / 2) (γ * s.val^2 / 2))
  refine ⟨r, lt_min hd (lt_min (half_pos hδ) (half_pos (mul_pos hγ (pow_pos s.property 2)))), ?_⟩
  intro i D ω Jhat hJhat φ hφ hc
  have hWidth : packet7InitialRadius D / 2 ∈ Icc lo (1/2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hDisc : s.val^2 ≤ (packet7C3Parameters D).discriminant :=
    packet7W4_selectedChart_discriminant_ge P i
  obtain ⟨L₀, N₀, hVac⟩ := hGuard D hWidth hDisc
  have hVac' (L : ℝ) (hL : L₀ ≤ L) := (eventually_ge_atTop N₀).mono fun N hN => hVac L hL N hN
  obtain ⟨raw, hRaw, hLimit⟩ := hPlane D hWidth hVac' ω Jhat hJhat hφ hc
  have hNorm : ‖((packet7C3Parameters D).discriminant : ℂ)‖ = (packet7C3Parameters D).discriminant :=
    Complex.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le
  have hSub : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball (min_le_left ..)
  have hrγ : r ≤ γ * ‖((packet7C3Parameters D).discriminant : ℂ)‖ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hNorm]; gcongr))
  have hCal (k : Fin 2) :
      AnalyticOnNhd ℂ (fun g => packet7C3WardLabelCalibration D g (ω k)) (ball 0 r) :=
    (analyticOnNhd_const.mul ((hCalibration i (ω k)).1.mono hSub)).inv
      (fun g hg => mul_ne_zero (Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).sqrtDisc_pos.ne')
        ((hCalibration i (ω k)).2 g (hSub hg)))
  refine ⟨fun g => ((∏ k, packet7C3WardLabelCalibration D g (ω k)) * 2) * raw g,
    (((Finset.univ : Finset (Fin 2)).analyticOnNhd_fun_prod
      (fun k _ => hCal k)).mul analyticOnNhd_const).mul (hRaw.mono (ball_subset_ball hrγ)), ?_⟩
  intro g hg
  have hgγ : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    rw [norm_div]
    have hΔ : 0 < ‖((packet7C3Parameters D).discriminant : ℂ)‖ := by
      rw [hNorm]
      exact (packet7C3Parameters D).discriminant_pos
    apply (div_lt_iff₀ hΔ).2
    exact ((mem_ball_zero_iff.mp hg).trans_le hrγ).trans_le
      (half_le_self (mul_nonneg hγ.le hΔ.le))
  exact hLimit g hgγ ((mem_ball_zero_iff.mp hg).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)))

end TiltedIsing.Impl.Reference.Packet7R1
