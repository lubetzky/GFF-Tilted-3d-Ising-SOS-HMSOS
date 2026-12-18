-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointSelectedCutoff
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # The joint UV input on all transfers of one selected chart -/

public section

open Filter Set Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- One disc on the selected member supplies the centered joint seed on
every opposite-transfer pair. Its coordinates are the actual cutoff limits. -/
theorem selectedNativeUVJointCentered_cutoffLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) r → ∀ w₁ w₂ : ℤˣ, ∀ᶠ L : ℝ in atTop,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∃ H : (ℤ × ℤ) → Alg (irDim c L), ∀ n, scalarPart (H n) = 0 ∧ parityMap _ (H n) = H n ∧
        ∀ u, Tendsto (fun N : ℤ =>
          let mode := nativeUVJointDensityMode D g L N w₁ w₂ (-n) n
          (basis _).coord u (mode - algebraMap ℂ _ (scalarPart mode))) atTop (𝓝 ((basis _).coord u (H n))) := by
  let lo := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := by unfold lo; positivity [s.property, P.hb]
  let K := Icc lo (1/2)
  have hK : K ⊆ Ioi 0 := fun _ hz => hlo.trans_le hz.1
  obtain ⟨γ, hγ, hLimit⟩ := nativeUVJointCentered_cutoffLimit_on_compact K isCompact_Icc hK
  refine ⟨s.val^2 * γ, mul_pos (pow_pos s.property _) hγ, ?_⟩
  intro i g hg w₁ w₂
  let D := packet7C3SelectedChart P i
  let c := packet7InitialRadius D
  have hDisc : s.val^2 ≤ ‖((packet7C3Parameters D).discriminant : ℂ)‖ := by
    calc
      _ ≤ (packet7C3Parameters D).sqrtDisc^2 :=
        pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
      _ = (packet7C3Parameters D).discriminant := (packet7C3Parameters D).sqrtDisc_sq
      _ = _ := ((Complex.norm_real _).trans
        (Real.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le)).symm
  have hNormalized : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    rw [norm_div, div_lt_iff₀ ((pow_pos s.property _).trans_le hDisc)]
    exact (mem_ball_zero_iff.mp hg).trans_le (by
      rw [mul_comm γ]
      exact mul_le_mul_of_nonneg_right hDisc hγ.le)
  have hWidth : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc : 0 < c/2 := hK hWidth
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / (c/2))] with L hL hSide
  have hT : 1 ≤ c/2*L := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hSide
  have hEach (n : ℤ × ℤ) := hLimit D hWidth L hL hT g hNormalized ![w₁,w₂] ![-n,n]
  choose H hH using hEach
  exact ⟨H, hH⟩

/-- A nonempty coordinate of the centered joint seed inherits any exact
cutoff evaluation of the uncentered mode, on the same transfer pair. -/
theorem nativeUVJointCentered_coord_eq_of_cutoffLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ)
    (H : Alg (irDim (packet7InitialRadius D) L))
    {u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hu : u.Nonempty)
    (v : ℂ) :
    let mode N := nativeUVJointDensityMode D g L N w₁ w₂ n₁ n₂
    Tendsto (fun N : ℤ => (basis _).coord u
      (mode N - algebraMap ℂ _ (scalarPart (mode N)))) atTop (𝓝 ((basis _).coord u H)) →
    Tendsto (fun N : ℤ => (basis _).coord u (mode N)) atTop (𝓝 v) →
    (basis _).coord u H = v := by
  intro mode hCentered hRead
  refine tendsto_nhds_unique hCentered (hRead.congr fun N => ?_)
  simp only [map_sub, coord_algebraMap_of_nonempty hu, sub_zero]

end TiltedIsing.Impl.Reference.Packet7R1
