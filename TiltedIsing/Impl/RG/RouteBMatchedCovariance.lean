-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
public import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory

import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceNormalSeries
import Mathlib.Tactic

/-! # Weighted lines and entries in the previous field units -/

public section

open scoped BigOperators InnerProductSpace
open Metric Set

namespace TiltedIsing.Impl.RG.Packet3

theorem packet8RouteB_shellEntry_le {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (l m : JetLeg × Pt) :
    ‖g.value l m‖ ≤ (cΓ * s) * s ^ (l.1.2.order + m.1.2.order) := by
  letI := S.normedGroup
  letI := S.innerSpace
  rw [S.gram]
  calc
    _ ≤ ‖S.left l‖ * ‖S.right m‖ := norm_inner_le_norm _ _
    _ ≤ (Real.sqrt (cΓ * s) * s ^ l.1.2.order) *
        (Real.sqrt (cΓ * s) * s ^ m.1.2.order) :=
      mul_le_mul (S.left_bound l) (S.right_bound m) (norm_nonneg _)
        (by positivity [S.gram_pos, S.scale_pos])
    _ = (Real.sqrt (cΓ * s) * Real.sqrt (cΓ * s)) * s ^ (l.1.2.order + m.1.2.order) := by
      rw [pow_add]
      ring
    _ = _ := by rw [Real.mul_self_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)]

/-- Compare a causal physical shell with its linear reference at the same
incoming ratio. The existing normalized curvature estimate controls the
signed weighted line and the signed entry at that ratio. -/
theorem packet8RouteB_curvatureDifference_of_normalized
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C γ μ : ℝ}
    (hμ : 0 < μ) (g g₀ : Fin 2 → ℝ × ℝ → ℂ)
    {c₁ cΓ : ℝ} (h₀ : SourceRGShellBounds D j κ c₁ cΓ g₀)
    (hΔ : SourceRGShellBounds D j κ C γ (fun w q => (μ : ℂ)⁻¹ * (g w q - g₀ w q))) :
    let s := infraredScale D.shell j
    let diff l m := (sourceRGShellPairing D g).value l m -
      (sourceRGShellPairing D g₀).value l m
    (∀ l m : JetLeg, let A x := ‖diff (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
      Summable A ∧ (∑' x, A x) ≤ (μ * C) * s ^ (l.2.order + m.2.order) / s) ∧
    ∀ l m, ‖diff l m‖ ≤ (μ * γ * s) * s ^ (l.1.2.order + m.1.2.order) := by
  intro s diff
  have h := sourceRGShellBounds_sub_of_normalizedCurvature hμ g g₀ hΔ
  have heq (l m : JetLeg × Pt) :
      diff l m = (sourceRGShellPairing D (fun w q => g w q - g₀ w q)).value l m := by
    dsimp only [diff]
    rw [sourceRGShellPairing_eq_curvaturePencil_of_bounds g g₀ h₀ h]
    simp [JetKernelOneStepPairingData.perturb]
  obtain ⟨T⟩ := h.1.2
  constructor
  · intro l m A
    dsimp only [A]
    simp_rw [heq]
    exact ⟨T.line_summable l m, T.line_bound l m⟩
  · intro l m
    rw [heq]
    exact packet8RouteB_shellEntry_le T l m

private theorem routeB_secant_of_disc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a B : ℝ} (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ f (ball 0 (a / 2)))
    (hB : ∀ z ∈ ball (0 : ℂ) (a / 2), ‖f z‖ ≤ B)
    {u v : ℂ} (hu : ‖u‖ ≤ a / 4) (hv : ‖v‖ ≤ a / 4) :
    ‖f v - f u‖ ≤ (B / (a / 8)) * ‖v - u‖ := by
  have hsmall (z : ℂ) (hz : z ∈ closedBall 0 (a / 4)) : z ∈ ball 0 (a / 2) := by
    rw [mem_closedBall_zero_iff] at hz
    exact mem_ball_zero_iff.mpr (hz.trans_lt (by linarith))
  have hdisc (z : ℂ) (hz : z ∈ closedBall 0 (a / 4)) :
      closedBall z (a / 8) ⊆ ball 0 (a / 2) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_closedBall_zero_iff] at hz
    apply mem_ball_zero_iff.mpr
    have h := norm_add_le (w - z) z
    rw [sub_add_cancel] at h
    linarith
  apply Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hf z (hsmall z hz)).differentiableAt) _ (convex_closedBall _ _)
      (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv)
  intro z hz
  have hd : DifferentiableOn ℂ f (closedBall z (a / 8)) :=
    fun w hw => (hf w (hdisc z hz hw)).differentiableAt.differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
    (fun w hw => hB w (hdisc z hz (sphere_subset_closedBall hw)))

/-- A change of the reference ratio has linear cost in the weighted line
sum and in each signed jet entry. Both estimates use the same ratio disc
and the ordinary reference bounds on that disc. -/
theorem packet8RouteB_referenceRatioDifference_of_shellBounds
    (D : AdaptedInfraredCutoffData) (j : ℕ) {a κ c₁ cΓ : ℝ}
    (ha : 0 < a) (ha₁ : a < 1)
    (hS : ∀ z : ℂ, ‖z‖ ≤ a → SourceRGShellBounds D j κ c₁ cΓ
      (criticalComplexShells D (fun _ => z) true j))
    {u v : ℂ} (hu : ‖u‖ ≤ a / 4) (hv : ‖v‖ ≤ a / 4) :
    let s := infraredScale D.shell j
    let P z := sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true j)
    (∀ l m : JetLeg, let A x := ‖(P v).value (l, x) (m, 0) - (P u).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x
      Summable A ∧ (∑' x, A x) ≤ (‖v - u‖ * (8 * c₁ / a) / s) *
        s ^ (l.2.order + m.2.order)) ∧
    ∀ l m, ‖(P v).value l m - (P u).value l m‖ ≤ (‖v - u‖ * (8 * cΓ / a) * s) *
      s ^ (l.1.2.order + m.1.2.order) := by
  intro s P
  have hB {z : ℂ} (hz : z ∈ ball (0 : ℂ) (a / 2)) : ‖z‖ ≤ a :=
    (mem_ball_zero_iff.mp hz).le.trans (by linarith)
  constructor
  · intro l m A
    let W x := jetKernelOneStepLineWeight κ s x
    obtain ⟨G, hG, hval⟩ := criticalComplexReferencePairing_analytic_weightedLine_of_shellControl
      D j l m ha (by simpa using ha₁) (z := 0) (fun w hw =>
        (hS w (by simpa [mem_sphere, dist_zero_right] using (mem_sphere.mp hw).le)).1.2)
    have hn (H : lp (fun _ : Pt => ℂ) 1) : ‖H‖ = ∑' x, ‖H x‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
      simp
    have hw (x : Pt) : 0 ≤ W x := by unfold W jetKernelOneStepLineWeight; positivity
    have hnorm (z : ℂ) (hz : z ∈ ball 0 (a / 2)) (x : Pt) :
        ‖G z x‖ = ‖(P z).value (l, x) (m, 0)‖ * W x := by
      rw [(hval z hz x).1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x),
        mul_comm]
    have hbound (z : ℂ) (hz : z ∈ ball 0 (a / 2)) :
        ‖G z‖ ≤ c₁ * s ^ (l.2.order + m.2.order) / s := by
      rw [hn]
      simp_rw [hnorm z hz]
      obtain ⟨S⟩ := (hS z (hB hz)).1.2
      exact S.line_bound l m
    have hu' : u ∈ ball 0 (a / 2) := mem_ball_zero_iff.mpr (hu.trans_lt (by linarith))
    have hv' : v ∈ ball 0 (a / 2) := mem_ball_zero_iff.mpr (hv.trans_lt (by linarith))
    have heq (x : Pt) : A x = ‖(G v - G u) x‖ := by
      rw [lp.coeFn_sub, Pi.sub_apply, (hval v hv' x).1, (hval u hu' x).1, ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x), mul_comm]
    refine ⟨?_, ?_⟩
    · have hm : Summable (fun x : Pt => ‖(G v - G u) x‖) := by
        simpa only [ENNReal.toReal_one, Real.rpow_one] using
          (lp.memℓp (G v - G u)).summable (by simp)
      exact hm.congr (fun x => (heq x).symm)
    rw [(tsum_congr heq).trans (hn _).symm]
    exact (routeB_secant_of_disc ha hG hbound hu hv).trans_eq (by ring)
  · intro l m
    let f (z : ℂ) := (P z).value l m
    have hf : AnalyticOnNhd ℂ f (ball 0 (a / 2)) :=
      (criticalComplexReferencePairing_analyticOnNhd D j l m).mono fun z hz =>
        mem_ball_zero_iff.mpr ((hB hz).trans_lt ha₁)
    have hb (z : ℂ) (hz : z ∈ ball 0 (a / 2)) :
        ‖f z‖ ≤ (cΓ * s) * s ^ (l.1.2.order + m.1.2.order) := by
      obtain ⟨S⟩ := (hS z (hB hz)).1.2
      exact packet8RouteB_shellEntry_le S l m
    exact (routeB_secant_of_disc ha hf hb hu hv).trans_eq (by ring)

/-- Restore the previous field units using the two separate divisors.
After the signed subtraction the first term varies the prepared covariance,
and the second varies one scalar divisor. -/
theorem packet8RouteB_oldPair_sub {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (t : ℕ) (l m : JetLeg × Pt)
    (hX : 1 + (X.history t).2 ≠ 0) (hY : 1 + (Y.history t).2 ≠ 0) :
    (Y.oldPair t).value l m - (X.oldPair t).value l m =
      (1 + (Y.history t).2)⁻¹ *
        ((Y.toPrimitive.paired t).value l m - (X.toPrimitive.paired t).value l m) +
      ((1 + (Y.history t).2)⁻¹ - (1 + (X.history t).2)⁻¹) *
        (X.toPrimitive.paired t).value l m := by
  simp only [Item5PrescribedExpansion.toPrimitive, rescalePairing]
  field_simp
  ring

/-- The Taylor chart tests only the plain jet entries. A signed line estimate
and a signed entry estimate suffice without a Gram realization of their difference. -/
theorem packet8RouteB_relativePairing_of_plainBounds {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (hD : D.loc = .taylor)
    (j : ℕ) (κ c₁ cΓ M d : ℝ)
    (hLine : let s := infraredScale D.shell j
      ∀ l m : JetLeg, let A x := ‖(Y.oldPair j).value (l, x) (m, 0) -
          (X.oldPair j).value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
        Summable A ∧ (∑' x, A x) ≤ (d * c₁ / s) * s ^ (l.2.order + m.2.order))
    (hEntry : let s := infraredScale D.shell j
      ∀ l m, ‖(Y.oldPair j).value l m - (X.oldPair j).value l m‖ ≤
        (d * cΓ * s) * s ^ (l.1.2.order + m.1.2.order)) :
    X.RelativePairing Y j κ c₁ cΓ M d := by
  unfold Item5PrescribedExpansion.RelativePairing
  dsimp only
  intro α β h
  have hn : α = none ∧ β = none := h.resolve_left (by simp [hD])
  obtain ⟨rfl, rfl⟩ := hn
  have hv (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l m : JetLeg × Pt) :
      sineWickCovariance g none none l m = g l m := by
    simp [sineWickCovariance, sineWickWeight, sineWickSite]
  simp only [hv, item5CenteredLegCost, Option.elim_none, one_mul]
  refine ⟨fun l m => ?_, fun l m => ?_⟩
  · obtain ⟨hs, ht⟩ := hLine l m
    refine ⟨hs, ht.trans_eq ?_⟩
    rw [pow_add]
    ring
  · refine (hEntry l m).trans_eq ?_
    rw [pow_add]
    ring

end TiltedIsing.Impl.RG.Packet3
