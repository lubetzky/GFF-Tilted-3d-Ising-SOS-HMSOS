-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledTorusDomination
import TiltedIsing.Impl.Reference.LabelledDerivativeLineRate
import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import all TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # A differentiated selected plane line with one changed incoming ratio -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open Filter MeasureTheory Metric GMT20Parameters
open scoped ENNReal Topology

private theorem absorbedTorusShellCoordinate_differentiableOn_ratio
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (w : ℤˣ) (a b : ℕ) (x : ℝ × ℝ) :
    DifferentiableOn ℂ (fun z => absorbedTorusShellCoordinate P c L j z w a b x)
      (ball 0 (1 / 2)) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold absorbedTorusShellCoordinate
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro n _
  let q := adaptedMode L n
  let χ := (P.irCutoff c j q : ℂ)
  have hχ : ‖χ‖ ≤ 1 := by
    simpa only [χ, Complex.norm_real, Real.norm_of_nonneg (P.irCutoff_mem c j q).1]
      using (P.irCutoff_mem c j q).2
  have hprod : ‖z * χ‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hχ).trans_lt
      ((mem_ball_zero_iff.mp hz).trans (by norm_num))
  have hne : 1 + z * χ ≠ 0 := by
    intro h
    have h' : z * χ = -1 := by linear_combination h
    simp [h'] at hprod
  have hden : DifferentiableAt ℂ (fun z : ℂ => 1 + z * χ) z :=
    (differentiableAt_const (c := (1 : ℂ))).add (differentiableAt_id.mul_const χ)
  unfold GMT20Parameters.shellMultiplier GMT20Parameters.absorbedShell
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (P.irShell c j q : ℂ) * (1 + z)) z :=
    ((differentiableAt_const (c := (1 : ℂ))).add differentiableAt_id).const_mul _
  exact ((((hnum.div hden hne).div_const (P.dispersion w (P.chart q))).const_mul _).mul_const _)

private theorem absorbedTorusShellCoordinate_tendsto_plane_ratio
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (a b j : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) (w : ℤˣ) (x : ℝ × ℝ) :
    Tendsto (fun L : ℝ => absorbedTorusShellCoordinate P c L j z w a b x) atTop
      (𝓝 (shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
        (a,b) x)) := by
  obtain ⟨K, _, hK⟩ := absorbedTorusShellCoordinate_sub_planar_le P hc a b
  let r : ℝ := ((2 : ℝ)^j)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hAt : Tendsto (fun L : ℝ => r * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_id
  have hInv : Tendsto (fun L : ℝ => ((r * L)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hAt)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun L : ℝ => K * r^(1+(a+b)) *
    (32 / (r*L)^2 * (1 + 16 / (r*L)^2))) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * |x.1|),
      eventually_ge_atTop (2 * |x.2|)] with L hL h₁ h₂
    exact hK j z hz w L hL x (by linarith) (by linarith)
  · simpa only [div_eq_mul_inv, mul_zero, zero_mul, add_zero] using
      (((hInv.const_mul 32).mul ((hInv.const_mul 16).const_add 1)).const_mul (K*r^(1+(a+b))))

/-- A guarded ratio change in a differentiated plane covariance keeps
the full weighted scale bound, uniformly through derivative order four.
The finite-period Cauchy estimate is taken before the plane limit. -/
theorem selectedOrdinary_planarCoordinate_weightedMass_sub_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ∀ (j : ℕ) (z z' : ℂ), ‖z‖ ≤ 1 / 4 → ‖z'‖ ≤ 1 / 4 →
        ∀ (w : ℤˣ) (a b : ℕ), a + b ≤ 4 →
        ∀ κ t : ℝ, 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let r := ((2 : ℝ)^j)⁻¹
        t ≤ r →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z w)) (a,b) x -
            shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z' w)) (a,b) x‖ₑ) ≤
          ENNReal.ofReal (B * r^(a+b) / r * ‖z-z'‖) := by
  obtain ⟨M, δ, hM, hδ, hLine⟩ := selectedOrdinary_torusCoordinate_domination P
  let γ := 3 * δ / 4
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨I, hI, hMass⟩ := weightedShellMass_of_decay hγ
  refine ⟨8*M*I, γ/4, by positivity, by positivity, ?_⟩
  intro i D Q c j z z' hz hz' w a b hab κ t hκ hκ₀ ht r htr
  have hc : 0 < c := packet7InitialRadius_pos D
  have hr : 0 < r := by dsimp [r]; positivity
  have hpt (x : ℝ × ℝ) :
      ‖shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z w)) (a,b) x -
        shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z' w)) (a,b) x‖ ≤
        (8*M * r^(1+(a+b)) * ‖z-z'‖) * Real.exp (-γ * √(r * ‖x‖)) := by
    have hlim (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) :=
      absorbedTorusShellCoordinate_tendsto_plane_ratio Q hc a b j u
        (hu.trans (by norm_num)) w x
    apply le_of_tendsto (((hlim z hz).sub (hlim z' hz')).norm)
    have hAtTop : Tendsto (fun L : ℝ => r * L) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hr).2 tendsto_id
    filter_upwards [hAtTop.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * |x.1|),
      eventually_ge_atTop (2 * |x.2|)] with L hL h₁ h₂
    let F (u : ℂ) := absorbedTorusShellCoordinate Q c L j u w a b x
    let N := M * r^(1+(a+b)) * Real.exp (-γ * √(r * ‖x‖))
    have hDiff := absorbedTorusShellCoordinate_differentiableOn_ratio Q c L j w a b x
    have hDeriv (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) (1/4)) : ‖deriv F u‖ ≤ N/(1/8) := by
      have hSub : closedBall u (1/8) ⊆ ball (0 : ℂ) (1/2) := by
        intro y hy
        exact mem_ball.mpr ((dist_triangle y u 0).trans_lt
          (by linarith only [mem_closedBall.mp hy, mem_closedBall.mp hu]))
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
        (hDiff.diffContOnCl_ball hSub) (fun y hy =>
          (hLine i j y (mem_ball_zero_iff.mp (hSub (sphere_subset_closedBall hy))).le
            w a b hab).2 hL x (by linarith) (by linarith))
    have hAt (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) (1/4)) : DifferentiableAt ℂ F u :=
      hDiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hu).trans_lt (by norm_num))))
    refine ((convex_closedBall (0 : ℂ) (1/4)).norm_image_sub_le_of_norm_deriv_le hAt hDeriv
      (mem_closedBall_zero_iff.mpr hz') (mem_closedBall_zero_iff.mpr hz)).trans_eq ?_
    dsimp only [N]
    ring
  refine (hMass hr (show 0 ≤ 8*M * r^(1+(a+b)) * ‖z-z'‖ by positivity) hκ hκ₀ ht htr _
    (fun x => ?_)).trans_eq ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpt x)
  · congr 1
    rw [pow_add, pow_one]
    field_simp [hr.ne']

end TiltedIsing.Impl.Reference.Packet7R1
