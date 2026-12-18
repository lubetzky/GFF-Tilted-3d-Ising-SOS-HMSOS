-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMomentumLimit

/-! # Plane limit of a transferred pair of receiving lines -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Metric Set GMT20Parameters TiltedIsing.Impl.RG
open scoped Topology

private theorem shellMultiplier_uniform_norm_bound (P : GMT20Parameters) {c : ℝ}
    (hc : 0 < c) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) :
    ∃ M ≥ 0, ∀ x, ‖P.shellMultiplier c j z w x‖ ≤ M := by
  have hcont := (P.contDiff_shellMultiplier c hc j hz w).continuous.norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) c).bddAbove_image hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ closedBall 0 c
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · have hn : ‖x‖ ≤ planeNorm x := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨abs_fst_le_planeNorm x, abs_snd_le_planeNorm x⟩
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    rw [P.shellMultiplier_eq_zero_of_le c hc j z w (hx.le.trans hn), norm_zero]
    exact le_max_right _ _

/-- The two actual absorbed lines of a routed loop have a plane limit at
a moving periodic transfer, with the inverse torus area. The second line
uses the shifted momentum and retains its own receiving shell and field
ratio. The single loop momentum is indexed by Fin 1. -/
theorem tendsto_nativeReceivingShellPair_at_transfer
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j k : ℕ) (u v : ℤˣ)
    (hj : ‖nativeStepRatio D g j‖ < 1) (hk : ‖nativeStepRatio D g k‖ < 1)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p)) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let G := P.shellMultiplier c j (nativeStepRatio D g j) u
    let H := P.shellMultiplier c k (nativeStepRatio D g k) v
    Tendsto (fun L : ℝ => ((L : ℂ)^2)⁻¹ *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes c L),
        G (adaptedMode L (m 0)) *
          H (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))
      atTop (𝓝 (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ, G (x 0) * H (x 0 + p))) := by
  intro c P G H
  have hc : 0 < c := by
    unfold c packet7InitialRadius
    exact div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  obtain ⟨M, hM, hG⟩ := shellMultiplier_uniform_norm_bound P hc j hj u
  obtain ⟨N, hN, hH⟩ := shellMultiplier_uniform_norm_bound P hc k hk v
  let F L (x : Fin 1 → ℝ × ℝ) := G (x 0) * H (x 0 + packet7C3WardPeriodicMode L (n L))
  let K (x : Fin 1 → ℝ × ℝ) := G (x 0) * H (x 0 + p)
  have hSupport : ∀ᶠ L in atTop, ∀ x, (∃ i, c ≤ planeNorm (x i)) → F L x = 0 :=
    .of_forall fun L x ⟨i, hi⟩ => by
      rw [Fin.eq_zero i] at hi
      simp [F, G, P.shellMultiplier_eq_zero_of_le c hc j _ u hi]
  have hBound : ∀ᶠ L in atTop, ∀ x, ‖F L x‖ ≤ M * N :=
    .of_forall fun L x => by
      change ‖G (x 0) * H (x 0 + packet7C3WardPeriodicMode L (n L))‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hG _) (hH _) (norm_nonneg _) hM
  have hConv (x : Fin 1 → ℝ × ℝ) (q : ℝ → Fin 1 → ℝ × ℝ)
      (hq : Tendsto q atTop (𝓝 x)) : Tendsto (fun L => F L (q L)) atTop (𝓝 (K x)) := by
    have he := ((continuous_apply 0).tendsto x).comp hq
    have hGc : Continuous G := (P.contDiff_shellMultiplier c hc j hj u).continuous
    have hHc : Continuous H := (P.contDiff_shellMultiplier c hc k hk v).continuous
    exact ((hGc.tendsto _).comp he).mul ((hHc.tendsto _).comp (he.add hn))
  have hLoop := tendsto_antiperiodic_loopSum hc (mul_nonneg hM hN) F K hSupport hBound hConv
  let a := ((2 * Real.pi : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply (hLoop.const_mul (a^2)⁻¹).congr'
  apply Eventually.of_forall
  intro L
  simp only [Nat.reduceMul, Complex.ofReal_div, ← mul_assoc]
  congr 1
  change (a^2)⁻¹ * (a / (L : ℂ))^2 = ((L : ℂ)^2)⁻¹
  rw [div_pow, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
