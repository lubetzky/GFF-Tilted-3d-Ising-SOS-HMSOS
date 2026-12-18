-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardUVPointProfile
public import TiltedIsing.Impl.RG.DensityWardSelectedUVAnalytic
import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected signed UV orders give one spatial profile per chart and
chirality, with all tested zero-stop limits on a common coupling disc. -/
theorem selectedWardUVPointProfile
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∃ uv : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → (ℝ × ℝ) → ℂ,
      (∀ i w g, g ∈ ball (0 : ℂ) d → ∀ R : ℝ, ContinuousOn (uv i w g) (ball 0 R)) ∧
      ∀ i w (F : Fin 2 → (ℝ × ℝ) → ℂ), (∀ k, HasCompactSupport (F k)) →
        let D := packet7C3SelectedChart P i
        let G := packet7C3Parameters D
        let φ p := F 0 (G.chart (-p)) * F 1 (G.chart p)
        Continuous φ → HasCompactSupport φ →
        ∀ g ∈ ball (0 : ℂ) d, Tendsto
          (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
            scalarPart (packet7C3WardZeroStopWeights D g L.val N w w (F 0) (F 1)).1.mixedLog)
          atTop (𝓝 (∫ p, φ p * uv i w g p)) := by
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  obtain ⟨δ, hδ, hGuard⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc
    (Icc lo (1/2)) isCompact_Icc (fun _ h => hlo.trans_le h.1) (s.val^2) (pow_pos s.property 2)
  obtain ⟨γ, hγ, M, hM, hMeasures⟩ :=
    packet7C3WardUVScalar_iteratedPlane_on_interval_of_vacuum_with_orders (hi := 1/2) hlo
  let I := W.weights × DressedSourceParameter s.val b
  let D (i : I) := packet7C3SelectedChart P i
  let G (i : I) := packet7C3Parameters (D i)
  have hWidth (i : I) : packet7InitialRadius (D i) / 2 ∈ Icc lo (1/2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hDisc (i : I) : s.val^2 ≤ (G i).discriminant :=
    packet7W4_selectedChart_discriminant_ge P i
  let hOrders (i : I) (w : ℤˣ) :=
    let ⟨L₀, hWindow⟩ := hGuard (D i) (hWidth i) (hDisc i)
    hMeasures (D i) (hWidth i)
      (fun L hL => (eventually_ge_atTop hWindow.choose).mono
        fun N hN => hWindow.choose_spec L hL N hN) (fun _ => w)
  let V (i : I) (w : ℤˣ) := (hOrders i w).choose
  let d := min (δ / 2) (γ * s.val^2 / 2)
  let z (i : I) (g : ℂ) := g / ((G i).discriminant : ℂ)
  let c (i : I) (w : ℤˣ) (g : ℂ) := (∏ _ : Fin 2, packet7C3WardLabelCalibration (D i) g w) * 2
  let uv (i : I) (w : ℤˣ) (g : ℂ) (p : ℝ × ℝ) :=
    c i w g * ∑' n, z i g ^ n * wardUVPointOrder (packet7InitialRadius (D i) / 2) (V i w n) p
  have hz (i : I) (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) : ‖z i g‖ < γ := by
    have hn : ‖((G i).discriminant : ℂ)‖ = (G i).discriminant :=
      Complex.norm_of_nonneg (G i).discriminant_pos.le
    change ‖g / ((G i).discriminant : ℂ)‖ < γ
    rw [norm_div, hn]
    apply (div_lt_iff₀ (show 0 < (G i).discriminant from (G i).discriminant_pos)).2
    refine ((mem_ball_zero_iff.mp hg).trans_le (min_le_right ..)).trans_le ?_
    exact (half_le_self (mul_nonneg hγ.le (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hDisc i) hγ.le)
  have hSeries (i : I) (w : ℤˣ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) :=
    wardUVPointSeries_test (packet7InitialRadius (D i) / 2) (V i w)
      (hOrders i w).choose_spec.1 hγ hM (hOrders i w).choose_spec.2.1 (z i g) (hz i g hg)
  refine ⟨d, lt_min (half_pos hδ) (half_pos (mul_pos hγ (pow_pos s.property 2))), uv,
    fun i w g hg R => continuousOn_const.mul ((hSeries i w g hg).1 R), ?_⟩
  intro i w F hF D' G' φ hφ hc g hg
  have hLimit := (hOrders i w).choose_spec.2.2 F hF hφ hc g (hz i g hg)
    ((mem_ball_zero_iff.mp hg).trans_le (min_le_left ..))
  convert hLimit using 2
  change (∫ p, φ p * (c i w g * _)) = _
  simp_rw [mul_left_comm (φ _) (c i w g), integral_const_mul, (hSeries i w g hg).2 φ hφ hc]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
